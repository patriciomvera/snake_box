import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 6494001586253917896712) (lf 57349)) (node (lf 8191210140077751713934) (lf 734172511369134104) (lf 8707746005082144538672) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 98966247473176) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12618104422856248573974) (lf 10402988040) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 79791760533807327459983364) (lf 1729453182927241280) (lf 6494001588452941152268) (lf 79791760533807327459983364)) (node (lf 7046897701) (lf 1008913530458210348) (lf 130855843250256) (lf 7046897701)) (node (lf 141300197744825) (lf 8855355975473992138780) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587295) (lf 891797948303196180) (lf 17114587295) (lf 17114587295))) (node (node (lf 3288473615) (lf 3457325) (lf 8560036929110215540756) (lf 3288473615)) (node (lf 131403384938639) (lf 1144031966183538774) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 117659287601196) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171548823) (lf 3490145) (lf 8560172045895129923620) (lf 118208171548823)) (node (lf 101716973625493) (lf 1008901980485435408) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 123157516910646) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 16577880279) (lf 8707655911099364409352) (lf 1335443)) (node (lf 6510092317) (lf 13087473688) (lf 8707908134668730171440) (lf 6510092317)) (node (lf 1466539) (lf 8855446045267516456984) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 698140415009931276) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3318163) (lf 107761535320076) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 13087653934) (lf 140753863966836) (lf 8633859947400709554314)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 10403102742) (lf 876647) (lf 876647))) (node (node (lf 10134659219) (lf 3506487) (lf 140747421515796) (lf 10134659219)) (node (lf 62126769446959) (lf 810731499300257808) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044945627757707400) (lf 105564793733166) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161865) (lf 1044931880975925296) (lf 7584161865) (lf 7584161865))) (node (node (lf 1253401) (lf 3162479) (lf 9445831934216913190948) (lf 1253401)) (node (lf 65424633159703) (lf 12214255632) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843385361) (lf 131954281152576) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084186193) (lf 16375832692) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 11074117765) (lf 17248985321) (lf 108860778528776) (lf 11074117765)) (node (lf 99517413499013) (lf 1080971123422527516) (lf 9445669815625443835960) (lf 99517413499013)) (node (lf 12953559197) (lf 7084324429206577840156) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3326223) (lf 6789140487533087719438) (lf 112711552835723)) (node (lf 130304007577765) (lf 900827140743299136) (lf 130304007577765) (lf 130304007577765)) (node (lf 125908377247941) (lf 9371810767442782191646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1130512369127571492) (lf 1925283) (lf 1925283))) (node (node (lf 99516339626131) (lf 3293509) (lf 8560117995003019984918) (lf 99516339626131)) (node (lf 132504104607917) (lf 954848888546885648) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344237589254090412032012) (lf 7527136372163099492404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 936849887965347896) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 3416479) (lf 107763280150566) (lf 828746454143238280)) (node (lf 135801968418983) (lf 13690830864) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167571) (lf 123158993305676) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 6051162634893771505672) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9597689991) (lf 115457138711704186634747998) (lf 6493893502061884063756) (lf 9597689991)) (node (lf 1035927981061849222) (lf 10603749406) (lf 129755526299716) (lf 1035927981061849222)) (node (lf 12953575607) (lf 7822239228152575868956) (lf 12953575607) (lf 12953575607)) (node (lf 1008927826794610844) (lf 1130512367651176462) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9961448981879765196806) (lf 3244321) (lf 107761669537806) (lf 9961448981879765196806)) (node (lf 61026184060943) (lf 13422362691) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512007) (lf 7527082324569524437036) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 3211601) (lf 9445480653445977653284) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 1144001175226662928) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 139650057355316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 13154607172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 85837127663780156267462668) (lf 94568939094032) (lf 9445804913718660546598) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 6346391613663047041048) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319253) (lf 1130480481410842632) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419117745) (lf 8707529810309797806088) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 1106053) (lf 1675403389523623988) (lf 91268592222216) (lf 1106053)) (node (lf 6509813789) (lf 783715955561054232) (lf 8560181059691454447664) (lf 6509813789)) (node (lf 516139) (lf 7379562404179991855128) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 1062934733338279944) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900803497552822404) (lf 141304358904001) (lf 8560036924712169029644) (lf 900803497552822404)) (node (lf 7046832137) (lf 11543273516) (lf 9445777915210640457808) (lf 7046832137)) (node (lf 141300197728433) (lf 116558702215196) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490641) (lf 16845537300) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 26939175837705) (lf 3408175) (lf 8707655917696434176020) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 1144037461594194016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147973) (lf 131952938975276) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488019) (lf 3260771) (lf 9076689887159191650340) (lf 100615985488019)) (node (lf 134702322458773) (lf 819754091852234768) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 8265042170506912530496) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 13959913552) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 872488965) (lf 17114783927) (lf 7231952413996934955016) (lf 872488965)) (node (lf 6510092305) (lf 774708756574732316) (lf 8781713125362212110384) (lf 6510092305)) (node (lf 2056363) (lf 139648178307096) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037))) (node (node (lf 42332338626571) (lf 3482023) (lf 108861046964236) (lf 42332338626571)) (node (lf 59926672416781) (lf 1008905283517022260) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 8264952079822667284510) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1071941933532561430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161207443) (lf 3440955) (lf 7305649325995941199894) (lf 14161207443)) (node (lf 7583703085) (lf 1008889885857349648) (lf 7583703085) (lf 7583703085)) (node (lf 1679563) (lf 9371846805035894243374) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 1062946277337956400) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910025) (lf 3375473) (lf 96768163708966) (lf 1677910025)) (node (lf 93696104703966975552176150) (lf 954868679756480528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396716473473078722576) (lf 112163608428616) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084153393) (lf 17181139072) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 13221798021) (lf 140753999134952) (lf 8707800026287440527368) (lf 13221798021)) (node (lf 1026919682631049378) (lf 1144000075715338268) (lf 134152767569976) (lf 1026919682631049378)) (node (lf 864795044384964764) (lf 94568469331996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552966797) (lf 3162391) (lf 6789149494732342476814) (lf 112711552966797)) (node (lf 103915460010125) (lf 954868685058244672) (lf 103915460010125) (lf 103915460010125)) (node (lf 7822338331541218279556) (lf 8265096195010743402526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130531060825522212) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3260743) (lf 114359276273686) (lf 99516339658901)) (node (lf 131954281685166) (lf 1144000075715018768) (lf 131954281685166) (lf 131954281685166)) (node (lf 114912724082885) (lf 105565196386356) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 1130531062167699512) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 101165338640520) (lf 3441023) (lf 8560181054193896308774) (lf 101165338640520)) (node (lf 135801968320663) (lf 1080987063388209168) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 123159530176596) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 7674476113383164837896) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 10134610055) (lf 115457101795695841518534718) (lf 6789068428839538032652) (lf 10134610055)) (node (lf 2617548809) (lf 783720904101576748) (lf 140750642741316) (lf 2617548809)) (node (lf 12819292335) (lf 7379562406379015110684) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911367) (lf 3260709) (lf 140747018862606) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 1080976073842098252) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430036103) (lf 100067101294636) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650343447) (lf 3424597) (lf 8560081973902582349860) (lf 30238650343447)) (node (lf 64325255864341) (lf 900814488306286608) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 7896071254737473241142) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735787) (lf 1062957274601717828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 990878240020267148) (lf 105564055535632) (lf 7674674293757002055728) (lf 990878240020267148)) (node (lf 4362543129) (lf 86871619387416) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269653364932) (lf 1130493675550572552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464107209818288) (lf 7674521149379438624776) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 1597573) (lf 16443547829) (lf 9002758780282980319240) (lf 1597573)) (node (lf 4362330129) (lf 864780748853870616) (lf 8707800048277673082928) (lf 4362330129)) (node (lf 1548467) (lf 7822320290746845429784) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 1130537656016338952) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 109961364447364) (lf 17248821441) (lf 7674638245168773726220) (lf 109961364447364)) (node (lf 10920940896786848186376) (lf 878301994572759086) (lf 129757942218856) (lf 10920940896786848186376)) (node (lf 1153027620231151800) (lf 123155772080156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 1130537656821645332) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 44533509398541) (lf 3244337) (lf 8707691946493453205524) (lf 44533509398541)) (node (lf 3288719405) (lf 1144046259834699888) (lf 3288719405) (lf 3288719405)) (node (lf 128106595147913) (lf 7084369475098456277038) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3309929) (lf 130852890460196) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 1080962874132037648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 112163071557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202601) (lf 1098992668690514000) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630618117) (lf 140204310192311) (lf 8707691939896383438856) (lf 4630618117)) (node (lf 319523) (lf 864776894657355804) (lf 9445831940813982957616) (lf 319523)) (node (lf 4362575925) (lf 7526983236581629083676) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587))) (node (node (lf 42334217707533) (lf 3227913) (lf 8781587004781436207116) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 864791194952532022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 100066161770526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 792723697592205339) (lf 1876163) (lf 1876163))) (node (node (lf 29139004497941) (lf 3350935) (lf 91269531746326) (lf 29139004497941)) (node (lf 4362477585) (lf 711654505045000208) (lf 4362477585) (lf 4362477585)) (node (lf 1663115) (lf 123156980039726) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 1107982275759226928) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3825410069) (lf 3195253) (lf 9076590809066900946982) (lf 3825410069)) (node (lf 101717107957911) (lf 1144019866924613648) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 123158724870216) (lf 15101206729) (lf 15101206729)) (node (lf 111225898279995991999184944) (lf 1071984265065775208) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 1543577607) (lf 140753999036600) (lf 130851011411976) (lf 1543577607)) (node (lf 1368103) (lf 819741998096760862) (lf 9445777902016500924472) (lf 1368103)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828892453707914) (lf 3391773) (lf 9445480641351349747726) (lf 918828892453707914)) (node (lf 8707709976289488486564) (lf 1080969471201927232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630279) (lf 123155906297886) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130537657895387172) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3408201) (lf 6494001601647080685604) (lf 117110136316053)) (node (lf 12282405043) (lf 819741997224149008) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 109963242962996) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 1130537659237564472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 253979) (lf 3342721) (lf 127554489745446) (lf 253979)) (node (lf 9076626847213796245654) (lf 17046683664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 6124958618387998687240) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13355901063) (lf 9445881521099733975230) (lf 8707529812508821061644) (lf 13355901063)) (node (lf 7046832167) (lf 864785697394393132) (lf 9445669823322025230406) (lf 7046832167)) (node (lf 17114325167) (lf 8855301932278463594524) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 738675560972320788) (lf 1843423) (lf 1843423))) (node (node (lf 783713206178758790) (lf 3309863) (lf 8707538824106122330132) (lf 783713206178758790)) (node (lf 105015240155303) (lf 14228414548) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47832447049751) (lf 3490135) (lf 9445525689442251440164) (lf 47832447049751)) (node (lf 101716973740197) (lf 11543085072) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730823) (lf 8265042165009354391606) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 1098986071620747332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302559) (lf 117660831105040) (lf 8781478938181588418608) (lf 1302559)) (node (lf 12416639157) (lf 7379481339386699038744) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1597575) (lf 69826975260759) (lf 7305703361494888349704) (lf 1597575)) (node (lf 4362313753) (lf 1008895936929988632) (lf 129754184122416) (lf 4362313753)) (node (lf 1564851) (lf 9371846792941266337816) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1153059502443986952) (lf 778333) (lf 778333))) (node (node (lf 5033271307) (lf 3187075) (lf 9002803818478277361676) (lf 5033271307)) (node (lf 11611234443) (lf 1008901984982138926) (lf 140753058660456) (lf 11611234443)) (node (lf 565315) (lf 6420241643651337650206) (lf 565315) (lf 565315)) (node (lf 843877) (lf 792718756635082774) (lf 843877) (lf 843877))) (node (node (lf 5436219409) (lf 3359031) (lf 108861583835156) (lf 5436219409)) (node (lf 4362477615) (lf 702645106632753168) (lf 4362477615) (lf 4362477615)) (node (lf 128107132035209) (lf 7527136368864564609070) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551489900690) (lf 3244397) (lf 8707908128071660404772) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 918834384642424848) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 9371909865326282195008) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 15838961772) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10000343173) (lf 16577896633) (lf 107761266884616) (lf 10000343173)) (node (lf 1466531) (lf 900827138327379996) (lf 108863999754296) (lf 1466531)) (node (lf 4094074909) (lf 86871887822876) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 936833944040112140) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 8781713105571002810380) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 12215148598) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907840344261) (lf 7896071241543333707806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 828752499644497956) (lf 1892547) (lf 1892547))) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 9445525681745670045718) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 819740897712504848) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535388872717) (lf 7084369478396991160372) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 882806692436803640) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 3309943) (lf 101166210285606) (lf 84122774184073)) (node (lf 101717107859607) (lf 13422362640) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 139651399532616) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225898279994892218925104) (lf 1130534364192292972) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 2617368583) (lf 2056435) (lf 8707908112678497615880) (lf 2617368583)) (node (lf 127005875364007) (lf 918841536971112478) (lf 8560226106682844512324) (lf 127005875364007)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 828747553117241358) (lf 15101304989) (lf 15101304989))) (node (node (lf 25840603766799) (lf 3359007) (lf 8707655914397899292686) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 1144019866924638272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 98531217821732469624815622) (lf 7084333445201925619756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 792724797103849499) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283269) (lf 3440973) (lf 91270471270436) (lf 117110136283269)) (node (lf 16308953267) (lf 954849988058529808) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 8855446060660679245876) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 1130512371275055172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269899) (lf 89620666875920) (lf 135251071254566) (lf 1269899)) (node (lf 35737953558581) (lf 7379400274593406222360) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879364) (lf 139653010145376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057660081) (lf 8707502788712033533960) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1677860873) (lf 70927023743073) (lf 6789140486433576091660) (lf 1677860873)) (node (lf 3825606693) (lf 918841537910636588) (lf 134153707094086) (lf 3825606693)) (node (lf 4362543153) (lf 7822320292945868685340) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 792718756500865044) (lf 17114587351) (lf 17114587351))) (node (node (lf 44531361898509) (lf 3522857) (lf 7305649324896429572116) (lf 44531361898509)) (node (lf 131403519221903) (lf 1080981571400237142) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 3490139) (lf 8707691955289546227748) (lf 100615582834835)) (node (lf 134702322573477) (lf 864786790262095888) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040681671) (lf 112162400469046) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 1044943975603830854) (lf 16175194287) (lf 16175194287))) (node (node (lf 855771350710796430) (lf 1335312) (lf 7305793455477668479024) (lf 855771350710796430)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104422856248672326) (lf 1130511267736879112) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275)))))) (node (node (node (node (node (lf 90117) (lf 1675403390463279156) (lf 6789149491433807593480) (lf 90117)) (node (lf 2080612377) (lf 702645109250031640) (lf 9445615768031868780592) (lf 2080612377)) (node (lf 499763) (lf 7084369463003828371480) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 16845438984) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 110511187370119) (lf 17249067249) (lf 6789149493632830849036) (lf 110511187370119)) (node (lf 7046733833) (lf 1080958479508570156) (lf 140751448047696) (lf 7046733833)) (node (lf 141300197744817) (lf 112160655638556) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297))) (node (node (lf 5435957263) (lf 3506477) (lf 6789194534027151147028) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 15033720928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12101424440460528091144) (lf 8855446056262632734764) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834823) (lf 3514795) (lf 108862657576996) (lf 100615582834823)) (node (lf 134702591025317) (lf 1080959575597105168) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159878) (lf 9371954895824997842998) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 1130537660177088582) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1597587) (lf 16577880247) (lf 8781442887394336833544) (lf 1597587)) (node (lf 4362280977) (lf 1143997876692082712) (lf 8781695110963702595632) (lf 4362280977)) (node (lf 1466523) (lf 123155503644696) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 738675560435449868) (lf 778267) (lf 778267))) (node (node (lf 13624270987) (lf 3326211) (lf 8560172032700990390284) (lf 13624270987)) (node (lf 1417261) (lf 819754099167117364) (lf 140753998184566) (lf 1417261)) (node (lf 1630403) (lf 7084333437505344225310) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 16845553686) (lf 942183) (lf 942183))) (node (node (lf 12013707411) (lf 3277113) (lf 6125057705276382412822) (lf 12013707411)) (node (lf 62125695688721) (lf 819738698689216528) (lf 62125695688721) (lf 62125695688721)) (node (lf 1044949476249747592) (lf 9371810776238875213870) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282160193960349040712) (lf 1130531061630828592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1677910037) (lf 3244399) (lf 6789194543922755797030) (lf 1677910037)) (node (lf 93694038668630720082395158) (lf 1144014369366392848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192721) (lf 9372026958916594040896) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186161) (lf 16846323828) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 13221601413) (lf 17248985273) (lf 9445624753240890982408) (lf 13221601413)) (node (lf 125906229502117) (lf 10940022812) (lf 127555697705016) (lf 125906229502117)) (node (lf 12685058221) (lf 7527046286976412385308) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1062934733606715404) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3457297) (lf 90169483231246) (lf 95118293049477)) (node (lf 103915728511117) (lf 918839888039215168) (lf 103915728511117) (lf 103915728511117)) (node (lf 117111747289221) (lf 109961766567966) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851))) (node (node (lf 117108525670547) (lf 3162439) (lf 8707691947592964833302) (lf 117108525670547)) (node (lf 105564995961004) (lf 1008892084880637968) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827885064449117683724) (lf 7896071253637961613364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 12349300792) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122707067016) (lf 3359103) (lf 8560172046994641551398) (lf 84122707067016)) (node (lf 135801968418967) (lf 1144026463994478608) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 6493884492663606050824) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 10134560903) (lf 115457138711704186634747966) (lf 7674485122781442850828) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 13087522846) (lf 130855037943876) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 8264961085922410414108) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911371) (lf 3326241) (lf 108861181181966) (lf 96217938911371)) (node (lf 61026049777679) (lf 13423370312) (lf 61026049777679) (lf 61026049777679)) (node (lf 118210990497927) (lf 7822230229749414133804) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 828753599156125734) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957683957892) (lf 3244369) (lf 6789194542823244169252) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 783720896249823248) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 7379562420672666271798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999))) (node (node (lf 103914386137229) (lf 94562496643088) (lf 9445831935316424818726) (lf 103914386137229)) (node (lf 3825655833) (lf 7084261376612771282968) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 1130481580922486792) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014928) (lf 9445399573259522048008) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 1138821) (lf 16443662549) (lf 8560036922513145774088) (lf 1138821)) (node (lf 2080579601) (lf 810731500307120152) (lf 9445624775231123537968) (lf 2080579601)) (node (lf 417835) (lf 8265006119719660945432) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 109960357789828) (lf 141304358772929) (lf 8707610877302113878028) (lf 109960357789828)) (node (lf 7046897673) (lf 13087637548) (lf 8781713142954398154832) (lf 7046897673)) (node (lf 141300197695665) (lf 9371900838335818137628) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 1044920335634071572) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361882121) (lf 3440943) (lf 7231952420594004721684) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 16107462768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 110514274869385) (lf 139649520484396) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1153012774474874918) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532435) (lf 3178857) (lf 114360215797796) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 864790088797028368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 109964048269376) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926084202605) (lf 16846028880) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 2483101701) (lf 16577781975) (lf 7674674271766769500168) (lf 2483101701)) (node (lf 10625756967207314882584) (lf 783715955829489692) (lf 9003074054247129382960) (lf 10625756967207314882584)) (node (lf 2056347) (lf 6346391615862070296604) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888523) (lf 3547567) (lf 114358605185036) (lf 24740957888523)) (node (lf 59926403915789) (lf 1080971125033140276) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 98966650126366) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1107970730551590934) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3473723) (lf 90170020102166) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 1080947480969019408) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772262603) (lf 8855355985369596788782) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 1130533260654116912) (lf 16175145189) (lf 16175145189))) (node (node (lf 3825410071) (lf 3408241) (lf 8560081975002093977638) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 1008911876090232848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 9371864833728054919240) (lf 14027432137) (lf 14027432137)) (node (lf 62129454063665) (lf 17181925504) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7231862348606289805445) (lf 1153056760913526968) (lf 9445669789237164769288) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 774708756708950046) (lf 135252279214136) (lf 1026915284114751620)) (node (lf 1564735) (lf 6715398554930970476572) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1098963530625744908) (lf 6510321741) (lf 6510321741))) (node (node (lf 774704907278172292) (lf 3326231) (lf 91268994875406) (lf 774704907278172292)) (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412634141899923931268) (lf 116558836432926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1062939682415673380) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525703317) (lf 3293511) (lf 127553416003606) (lf 117108525703317)) (node (lf 131954281685164) (lf 774706000279355408) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082829) (lf 9371810779537410097204) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148748914294828) (lf 1130533261190987832) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 101165338624136) (lf 3473791) (lf 114360350015526) (lf 101165338624136)) (node (lf 7010591510958326464662) (lf 15033171984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 76974940848136) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11208351879) (lf 141304358887615) (lf 7674512144379207122956) (lf 11208351879)) (node (lf 7046750245) (lf 878297596391964716) (lf 114362497499206) (lf 7046750245)) (node (lf 12819292319) (lf 7527136358968959959068) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815))) (node (node (lf 10671480967) (lf 3326245) (lf 9445804900524521013262) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 13690830915) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 3359063) (lf 8707655926492527198244) (lf 47830836387863)) (node (lf 64324987297813) (lf 918828887084204048) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730827) (lf 8265006136212335362102) (lf 16040730827) (lf 16040730827)) (node (lf 16175194347) (lf 1130533261996294212) (lf 16175194347) (lf 16175194347))) (node (node (lf 990895282651873428) (lf 107215269134352) (lf 101166881374256) (lf 990895282651873428)) (node (lf 11511056563710617616408) (lf 8264916047727113371672) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 990909030104334484) (lf 747682759421771784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464106941382832) (lf 82472499068936) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 1138823) (lf 16443416757) (lf 9445480638052814864392) (lf 1138823)) (node (lf 6509813777) (lf 864774695835664408) (lf 8781587024572645507120) (lf 6509813777)) (node (lf 1548459) (lf 8265042148516679974936) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 1107970729612066824) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1138699) (lf 141303419248833) (lf 96766418878476) (lf 1138699)) (node (lf 1400875) (lf 864786796906020910) (lf 130857453863016) (lf 1400875)) (node (lf 1153027620231151792) (lf 9371954881531346681884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1107970730417373204) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473609) (lf 3162419) (lf 107762072190996) (lf 3288473609)) (node (lf 35737416622125) (lf 17046986878) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035269) (lf 100067235512366) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 882802294390292528) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 3342697) (lf 134151425392676) (lf 118209782145159)) (node (lf 9002857884217955877012) (lf 12080021520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 8855392024062220468288) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1130537660848177232) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 9372058511608756486326) (lf 8781478916191355863048) (lf 4630683653)) (node (lf 1351843) (lf 864780749122306076) (lf 9445840948013237714992) (lf 1351843)) (node (lf 4362575917) (lf 7822131141761518780444) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027))) (node (node (lf 42334217805837) (lf 3326217) (lf 127552744914956) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 900827140072210486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115941660810297348) (lf 9371765731446508404766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131))) (node (node (lf 46731190542357) (lf 3375425) (lf 6789194535126662774806) (lf 46731190542357)) (node (lf 7583834161) (lf 774704900767711248) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 9371954891426951331886) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1130538758212337712) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3277173) (lf 9445525690541763067942) (lf 31337759285257)) (node (lf 135802102669491) (lf 918844280247222288) (lf 135802102669491) (lf 135802102669491)) (node (lf 16174948553) (lf 9371954905720602493000) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 1130534363923857512) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 2617319431) (lf 140753864818872) (lf 134149546344456) (lf 2617319431)) (node (lf 3691372583) (lf 864780749256523806) (lf 7674737355146901635140) (lf 3691372583)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1130494775464869902) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980775231620) (lf 3440925) (lf 6789194530728616263694) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 12886237248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 56630687899719) (lf 9371954882630858309662) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626117) (lf 3539273) (lf 6789149506826970382372) (lf 99516339626117)) (node (lf 12148170899) (lf 864777994168942608) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1107986673805738040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286299) (lf 131954482479139) (lf 129753513033766) (lf 1286299)) (node (lf 9076653869361651826838) (lf 5829873772398985314328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 131955757547606) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 6493893499862860808200) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13356032135) (lf 9445881521099197104318) (lf 8781316788803793485836) (lf 13356032135)) (node (lf 3825524745) (lf 900827139401121836) (lf 127556637229126) (lf 3825524745)) (node (lf 17114325151) (lf 105563585773596) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 1130493676355878932) (lf 17114603743) (lf 17114603743))) (node (node (lf 9346855575561) (lf 3326247) (lf 9445408587055846572052) (lf 9346855575561)) (node (lf 97318524477583) (lf 14227767363) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 11141341222) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3359067) (lf 7305739405685070168100) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 1144008871808172048) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027382927) (lf 109963377180726) (lf 14027382927) (lf 14027382927)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563215) (lf 123156241842192) (lf 9002839867066505691184) (lf 2080563215)) (node (lf 106115288719513) (lf 8264925054926368129048) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 828747552714588168) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896691) (lf 6493992579054663139336) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204363) (lf 69826975031351) (lf 7674638242969750470664) (lf 1204363)) (node (lf 6509797401) (lf 1008913529116033048) (lf 134152230699056) (lf 6509797401)) (node (lf 1564843) (lf 112160387203096) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931))) (node (node (lf 9597722763) (lf 3195139) (lf 7674674273965792755724) (lf 9597722763)) (node (lf 15772000427) (lf 1080959579020197934) (lf 130857722298476) (lf 15772000427)) (node (lf 581699) (lf 7084324430306089467934) (lf 581699) (lf 581699)) (node (lf 876645) (lf 828747553654112278) (lf 876645) (lf 876645))) (node (node (lf 82209907429028706310520840) (lf 3408183) (lf 114359142055956) (lf 82209907429028706310520840)) (node (lf 3288719377) (lf 711652306021711888) (lf 3288719377) (lf 3288719377)) (node (lf 1044949476249747652) (lf 7822284274044454305838) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 936845489918836784) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026202252887867526) (lf 3260781) (lf 8781695104366632828964) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 954863182198259728) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843418129) (lf 8855446067257749012544) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084186217) (lf 16846258284) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11074084997) (lf 17249001705) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 1351717) (lf 954870333855924252) (lf 8560181064089500958776) (lf 1351717)) (node (lf 4094009373) (lf 9371657643955939688476) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 10403020812) (lf 1728715) (lf 1728715))) (node (node (lf 81000834017453136398098436) (lf 3211535) (lf 6493929531958414721038) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 13087719478) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713432342661) (lf 8265006123018195828766) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 1130504672546062372) (lf 1892515) (lf 1892515))) (node (node (lf 86321931657363) (lf 3178821) (lf 7305739397988488773654) (lf 86321931657363)) (node (lf 106114751783085) (lf 864776894657298448) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 7822239241346715402292) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130511270958104632) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 3449251) (lf 8560118003799113007142) (lf 101715094462613)) (node (lf 135802102669479) (lf 1144024264971190288) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 8855392030659290234956) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1130537662727225452) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4764852231) (lf 2056427) (lf 9445777875628221857800) (lf 4764852231)) (node (lf 819750800901554310) (lf 1008895937332641822) (lf 8707800059272789360708) (lf 819750800901554310)) (node (lf 4228243487) (lf 8264952078723155656732) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1130504671069667342) (lf 14832804045) (lf 14832804045))) (node (node (lf 81604190059559036492267526) (lf 3408159) (lf 9445525677347623534606) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 918844280247222307) (lf 1433647) (lf 1433647)) (node (lf 12027736550504384708614) (lf 7527055302971760164908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 3490125) (lf 8560036937906308562980) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 1008893184392282128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629901) (lf 123157382692916) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 936856485035114564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286173) (lf 107212852920336) (lf 140748629475366) (lf 1286173)) (node (lf 3825655861) (lf 8264843990133075312664) (lf 3825655861) (lf 3825655861)) (node (lf 12544200348022960848916) (lf 139654083887216) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419314385) (lf 6051198663690790535176) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 40133852274697) (lf 70927023743041) (lf 7305649320498383061004) (lf 40133852274697)) (node (lf 3288637449) (lf 963864889196724268) (lf 140750776959046) (lf 3288637449)) (node (lf 8657575993) (lf 8265042150715703230492) (lf 8657575993) (lf 8657575993)) (node (lf 14967038111) (lf 828747553519894548) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140973577) (lf 3375405) (lf 90169885884436) (lf 1140973577)) (node (lf 131403384971431) (lf 14362632278) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1062940781927301158) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 3318163) (lf 9445561718239270469668) (lf 118207768879251)) (node (lf 134702322573461) (lf 900815587817930768) (lf 134702322573461) (lf 134702322573461)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 1130531063107223622) (lf 17114718443) (lf 17114718443))) (node (node (lf 999886538786652302) (lf 548880) (lf 7674728336952530599984) (lf 999886538786652302)) (node (lf 12953526453) (lf 7084360455804573614104) (lf 12953526453) (lf 12953526453)) (node (lf 12617996332616565440534) (lf 891797947497889800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880243) (lf 8707601867903835865096) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 155659) (lf 1675403390463148084) (lf 7231871349203642138632) (lf 155659)) (node (lf 2080612369) (lf 734173610880778264) (lf 7674737344151785357360) (lf 2080612369)) (node (lf 499755) (lf 8264961083723387158552) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 1044920334828765192) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110511187370117) (lf 17249067233) (lf 7674593209172499939340) (lf 110511187370117)) (node (lf 3825606665) (lf 1080971124496269356) (lf 8707908152260916215888) (lf 3825606665)) (node (lf 106115557171377) (lf 7896161312436369653788) (lf 106115557171377) (lf 106115557171377)) (node (lf 8657838161) (lf 936833944576983060) (lf 8657838161) (lf 8657838161))) (node (node (lf 44533509398543) (lf 3522861) (lf 96766955749396) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 15033172035) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12101532530700077006856) (lf 123156845821996) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798631) (lf 1130537658029604902) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879239) (lf 3162467) (lf 8560181053094384680996) (lf 118207768879239)) (node (lf 134702591025301) (lf 11677319184) (lf 134702591025301) (lf 134702591025301)) (node (lf 999913480043151502) (lf 131953610063926) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372026984762366017710) (lf 1130538759688732742) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 9002803816279254106120) (lf 7158066364012550996100)) (node (lf 6509764625) (lf 734173611149213724) (lf 9003056039848619868208) (lf 6509764625)) (node (lf 2056371) (lf 9371954879332323426328) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 747682759690207244) (lf 680011) (lf 680011))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 8707745985290935238668) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 864790095440904244) (lf 8781713156148537688168) (lf 26941055082509)) (node (lf 1663171) (lf 8264925058224903012382) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 1044920335768289302) (lf 843811) (lf 843811))) (node (node (lf 14161191059) (lf 3359035) (lf 6493992586751244533782) (lf 14161191059)) (node (lf 4362477613) (lf 864774695634010128) (lf 4362477613) (lf 4362477613)) (node (lf 1044949476249731208) (lf 8855337970971087274030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145191) (lf 1062946276330831899) (lf 16175145191) (lf 16175145191))) (node (node (lf 13745439023113) (lf 3285391) (lf 7231916401692590342182) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 900825483422728208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396644407632368042000) (lf 139650862661696) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722499121) (lf 16510050422) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11074183301) (lf 16443580601) (lf 114358336749576) (lf 11074183301)) (node (lf 125905692565637) (lf 10469531676) (lf 129754720993336) (lf 125905692565637)) (node (lf 12685058205) (lf 8264916049926136627228) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112710479093893) (lf 3522833) (lf 8707601871202370748430) (lf 112710479093893)) (node (lf 130304812916909) (lf 918839882200670272) (lf 130304812916909) (lf 130304812916909)) (node (lf 125907840311429) (lf 8265060166213724373022) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 16845668388) (lf 1990819) (lf 1990819))) (node (node (lf 117110136283283) (lf 3211591) (lf 107762206408726) (lf 117110136283283)) (node (lf 131953275027628) (lf 1080949679992307728) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 16845832248) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 101165338640532) (lf 3383707) (lf 9445615762534310641702) (lf 101165338640532)) (node (lf 105015642742935) (lf 14227767312) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309199059) (lf 131955086458956) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 6789032397843495747592) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11208302727) (lf 115457138711704186634616894) (lf 8707502790911056789516) (lf 11208302727)) (node (lf 3288653861) (lf 1144001175226966046) (lf 134153572876356) (lf 3288653861)) (node (lf 12953575583) (lf 100066027552796) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 16845488142) (lf 8523620447) (lf 8523620447))) (node (node (lf 10671480971) (lf 3178789) (lf 127552879132686) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 954875284275494988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127007083520135) (lf 8264952087519248678956) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7305703376888051138596) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 810742494416699408) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 7527136373262611120182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 1044942876092203076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121506572181645) (lf 95668450738192) (lf 7231952435987167510576) (lf 121506572181645)) (node (lf 4362543157) (lf 8264852997332330070040) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 1130484879457419272) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014896) (lf 6124994647185017716744) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 1204357) (lf 16443662517) (lf 8707610875103090622472) (lf 1204357)) (node (lf 4362330137) (lf 819744752580083736) (lf 114361021104176) (lf 4362330137)) (node (lf 94905178124558540946620442) (lf 8855301930079440338968) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 1071941932593037320) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 900803497552822404) (lf 17248952545) (lf 6789194529629104635916) (lf 900803497552822404)) (node (lf 10920940892388130586632) (lf 1144008874291871788) (lf 9445795929609149972560) (lf 10920940892388130586632)) (node (lf 869299194305118384) (lf 117658213859356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473613) (lf 3457327) (lf 101165002326036) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 16107044931) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 8264952088618760306734) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1153059504457252902) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 3211625) (lf 127554355527716) (lf 100615985488007)) (node (lf 9002857885867424759972) (lf 918833285130780688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 9371846814931498893376) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 1044949473161969744) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 101164197019656) (lf 4630585349)) (node (lf 10625756967207180632080) (lf 810737553593761820) (lf 9445795912016963928112) (lf 10625756967207180632080)) (node (lf 9224227824150015983770) (lf 6715326497336932417564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 828747552983023628) (lf 1810635) (lf 1810635))) (node (node (lf 24740957921293) (lf 3178761) (lf 8560226075896518934540) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 12080930868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 7084369466302363254814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 747687700647411739) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3506491) (lf 6494001593950499291158) (lf 1220629)) (node (lf 62126769446957) (lf 10200743952) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980235) (lf 117659421818926) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 1071953478740197424) (lf 15638241481) (lf 15638241481))) (node (node (lf 31337759301641) (lf 3457393) (lf 8707655927592038826022) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 1080969471201902608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206733) (lf 116561655005256) (lf 15101206733) (lf 15101206733)) (node (lf 70926083956785) (lf 1062977065811017832) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 1105927) (lf 140753999134904) (lf 127552476479496) (lf 1105927)) (node (lf 1026919682161262724) (lf 783715955963707422) (lf 140749837434936) (lf 1026919682161262724)) (node (lf 4362592311) (lf 7084333436405832597532) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 698140415144149006) (lf 6510321693) (lf 6510321693))) (node (node (lf 918820095354028164) (lf 3490073) (lf 8560036925811680657422) (lf 918820095354028164)) (node (lf 130304812884109) (lf 1008913531800387648) (lf 130304812884109) (lf 130304812884109)) (node (lf 8412670170696942895236) (lf 117658348077086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3342663) (lf 134150485868566) (lf 99516071190661)) (node (lf 3691421747) (lf 783713199668314128) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 7527172400960118521908) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873101) (lf 1071957876786708536) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 3506559) (lf 8560226090190170095654) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1144037459110920208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 131955623329876) (lf 16309182611) (lf 16309182611)) (node (lf 132507191877809) (lf 8707493781512778776584) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13355835527) (lf 9445881521099734106334) (lf 81373255860236) (lf 13355835527)) (node (lf 3825606695) (lf 810742501865848876) (lf 8560226107782356140102) (lf 3825606695)) (node (lf 17114325175) (lf 7822284264148849655836) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999))) (node (node (lf 11745222791) (lf 3162407) (lf 6789077440436839301140) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 13691805772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 8265006130714777223212) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 3408215) (lf 9002803831672416895012) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 954857684640038928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027415695) (lf 105565330604086) (lf 14027415695) (lf 14027415695)) (node (lf 132507192090799) (lf 1071964473856475204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 990895282651873420) (lf 109964249595920) (lf 8560118009296671146032) (lf 990895282651873420)) (node (lf 106115288719541) (lf 94568200896536) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364884) (lf 1130494775062216712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818463007429755056) (lf 8707538817509052563464) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 1204359) (lf 1103514964915290292) (lf 6789194527430081380360) (lf 1204359)) (node (lf 6510092319) (lf 878307490654584856) (lf 9445669811227397324848) (lf 6510092319)) (node (lf 1548443) (lf 8855337958876459368472) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 1130538755527983112) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1006739467) (lf 1157564758318907584) (lf 8560081960708442816524) (lf 1006739467)) (node (lf 3154485291) (lf 864786790463569966) (lf 134155988795496) (lf 3154485291)) (node (lf 1153027620231119024) (lf 131951865233436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 738675561106538518) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5435957257) (lf 3391797) (lf 8560172037099036901396) (lf 5435957257)) (node (lf 26941189365777) (lf 17046683715) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912455598217) (lf 9371765740242601426990) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 6715326495144419672198) (lf 3178861) (lf 135250937036836) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 1144013269854748688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 116561118134336) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 15570526312) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630814725) (lf 17249001717) (lf 9445561702846107680776) (lf 4630814725)) (node (lf 1368227) (lf 864776894858919964) (lf 7674728341350577111096) (lf 1368227)) (node (lf 4362575901) (lf 8264852999531353325596) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019))) (node (node (lf 80999653353768227677749252) (lf 3195149) (lf 129751768203276) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1008906383028650038) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130500274499485732) (lf 1925351) (lf 1925351))) (node (node (lf 46732801155093) (lf 3473729) (lf 96767089967126) (lf 46732801155093)) (node (lf 7583703057) (lf 783712100156669968) (lf 7583703057) (lf 7583703057)) (node (lf 59928551710733) (lf 131953073193006) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1153018272033013808) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410057) (lf 3309941) (lf 7231952430489609371686) (lf 3825410057)) (node (lf 105015777091751) (lf 1008916274136809488) (lf 105015777091751) (lf 105015777091751)) (node (lf 16175079633) (lf 131954818023496) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991998988336) (lf 1130537662458789992) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 4764803079) (lf 1040507) (lf 135249057988616) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 864777994370547742) (lf 108864805060676) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 7084360458003596869660) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828892453707908) (lf 3473693) (lf 7674638246268285353998) (lf 918828892453707908)) (node (lf 8707709976289488486540) (lf 12885450816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 47833655336967) (lf 131951999451166) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 1153011673150554139) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525670533) (lf 3375437) (lf 7231871364596804927524) (lf 117108525670533)) (node (lf 16308936883) (lf 900806791724777488) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 112162266251316) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1130538758749208632) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302683) (lf 89620398407696) (lf 130853024677926) (lf 1302683)) (node (lf 9076653868811560468630) (lf 6641530511643681980440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 139652339056726) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347153) (lf 7674485120582419595272) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 7305658333200028598407) (lf 9408965512754617893054) (lf 82472767504396) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 918828887084204067) (lf 129755660517446) (lf 7046897703)) (node (lf 9371810785588483047582) (lf 9371810766343270563868) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 747682760227078164) (lf 15101321375) (lf 15101321375))) (node (node (lf 1140973581) (lf 3424553) (lf 6125057704176870785044) (lf 1140973581)) (node (lf 131403519221927) (lf 14228676692) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 109962706092076) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 16845684774) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 3391835) (lf 101166076067876) (lf 84023517546404981246148614)) (node (lf 134702591025331) (lf 810743593928343568) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966988943) (lf 9371846809433940754486) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 13288824902) (lf 17114734831) (lf 17114734831))) (node (node (lf 86441664369572064459407374) (lf 123158389325840) (lf 9076626843361478115376) (lf 86441664369572064459407374)) (node (lf 12953526455) (lf 8855220865286147522584) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 6789140484234552836104) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335435) (lf 13798700558169410289718) (lf 96766150443016) (lf 1335435)) (node (lf 4362313745) (lf 10939990040) (lf 135251742343216) (lf 4362313745)) (node (lf 1564827) (lf 116558433779736) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 1130481581190922252) (lf 1007709) (lf 1007709))) (node (node (lf 11476770955) (lf 3219847) (lf 101164465455116) (lf 11476770955)) (node (lf 11745452171) (lf 11678277678) (lf 140753461313646) (lf 11745452171)) (node (lf 614467) (lf 8264916051025648255006) (lf 614467) (lf 614467)) (node (lf 942181) (lf 882790749182656534) (lf 942181) (lf 942181))) (node (node (lf 1204243) (lf 3424567) (lf 127553281785876) (lf 1204243)) (node (lf 7583703087) (lf 774702701744422928) (lf 7583703087) (lf 7583703087)) (node (lf 936859236700815496) (lf 8265006131814288850990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 11812429872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551489900678) (lf 3309933) (lf 9445777891021384646692) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 1008906378532012048) (lf 65424767508503) (lf 65424767508503)) (node (lf 62128917192777) (lf 123158187999296) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 15973179502) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221568645) (lf 17249001657) (lf 8707745983091911983112) (lf 13221568645)) (node (lf 3557138469) (lf 1008895937198424092) (lf 114361557975096) (lf 3557138469)) (node (lf 12953559221) (lf 6420241642551826022428) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049483) (lf 3244303) (lf 6789077437138304417806) (lf 95118293049483)) (node (lf 103915728511141) (lf 900825489529700416) (lf 103915728511141) (lf 103915728511141)) (node (lf 125908377215173) (lf 8855301933377975222302) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190675) (lf 3195205) (lf 7674674279463350894614) (lf 99516071190675)) (node (lf 132503030849709) (lf 900805692213133328) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 8264961099116549947444) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 891813891691561016) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462601) (lf 3187075) (lf 8707691956389057855526) (lf 101715094462601)) (node (lf 135802102669463) (lf 1008918473160097808) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 116561923440716) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 5239505895649074839560) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4764917767) (lf 2089087) (lf 9445831918823750402056) (lf 4764917767)) (node (lf 1035927981531652258) (lf 1008913529518686238) (lf 9445669822222513602628) (lf 1035927981531652258)) (node (lf 8523341871) (lf 98966515908636) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961376916589078724614) (lf 3473695) (lf 101164599672846) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 918844288233209928) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430052551) (lf 8264925065921484406828) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1130500274633703462) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822122132367603810436) (lf 3539277) (lf 8707610890496253411364) (lf 7822122132367603810436)) (node (lf 1482805) (lf 1080950779503951888) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218401956012) (lf 1130517868833275972) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1946329101) (lf 89620801110032) (lf 8707908129171172032550) (lf 1946329101)) (node (lf 31339772813337) (lf 8855139800492854706200) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 108862054031430) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314353) (lf 6789068426640514777096) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4899086345) (lf 70927023611969) (lf 90169349013516) (lf 4899086345)) (node (lf 7046832165) (lf 963877534184423468) (lf 127557308317776) (lf 7046832165)) (node (lf 8657575985) (lf 109961632350236) (lf 8657575985) (lf 8657575985)) (node (lf 2089183) (lf 1130504671472320532) (lf 2089183) (lf 2089183))) (node (node (lf 26939175854089) (lf 3391789) (lf 6494001592850987663380) (lf 26939175854089)) (node (lf 131403384971407) (lf 14362001475) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535120437257) (lf 8855355984270085161004) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301511) (lf 3375457) (lf 7305793448880598712356) (lf 87421443301511)) (node (lf 103916265447589) (lf 918829986595848208) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 117659958689846) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1130533262130511942) (lf 16040943791) (lf 16040943791))) (node (node (lf 999903581552459926) (lf 1597456) (lf 107763951239216) (lf 999903581552459926)) (node (lf 12416622745) (lf 7379508360984463310872) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672278) (lf 1130512367248523272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13724904574675183108148) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 4362330141) (lf 878288798956634136) (lf 108863462883376) (lf 4362330141)) (node (lf 516147) (lf 100065759117336) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 1130531058946473992) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 83572078723204) (lf 17249067201) (lf 91268860657676) (lf 83572078723204)) (node (lf 7046897713) (lf 11544059948) (lf 8781695128555888640080) (lf 7046897713)) (node (lf 141300197728441) (lf 8855392004271011168284) (lf 141300197728441) (lf 141300197728441)) (node (lf 12987084341976450695248) (lf 10403086356) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1140957193) (lf 3359023) (lf 8560081965106489327636) (lf 1140957193)) (node (lf 8781442908838841073806) (lf 15033983072) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 9371954890327439704108) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1107976778201088038) (lf 6912794663) (lf 6912794663))) (node (node (lf 118209782161559) (lf 3195235) (lf 8707755005684329529380) (lf 118209782161559)) (node (lf 103915996881045) (lf 1144009971319816208) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074081079438) (lf 139650191573046) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 1153059506604736582) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1089541) (lf 17114783959) (lf 9445525674049088651272) (lf 1089541)) (node (lf 6510092313) (lf 878288799225069596) (lf 9445777897618454413360) (lf 6510092313)) (node (lf 1400987) (lf 131951596797976) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1155085) (lf 3449251) (lf 7674737324360576057356) (lf 1155085)) (node (lf 59926672416805) (lf 954862087988478004) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 95668115193886) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1130531059885998102) (lf 942187) (lf 942187))) (node (node (lf 12013723795) (lf 3391803) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 3288702993) (lf 900803493189845008) (lf 3288702993) (lf 3288702993)) (node (lf 1663051) (lf 109962840309806) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1062946279485440048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759301653) (lf 3342703) (lf 7674638259462424887334) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 918839882200645648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716465226405969936) (lf 8855355999663247949896) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084153425) (lf 16846340214) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 13221666949) (lf 17248886969) (lf 8560226073697495678984) (lf 13221666949)) (node (lf 810742502000967812) (lf 13087506460) (lf 130854232637496) (lf 810742502000967812)) (node (lf 12684992669) (lf 8855211860285916020764) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3195157) (lf 6494001589552452780046) (lf 112711552835717)) (node (lf 130304007577741) (lf 918841539252813888) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172896167502018) (lf 112160789856286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1044925283906158628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657349) (lf 3227975) (lf 108861718052886) (lf 86321931657349)) (node (lf 1080969475564880044) (lf 10469212176) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114897932) (lf 8855301945472603127860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 1044936279022436408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 828746454143238280) (lf 3408255) (lf 108862791794726) (lf 828746454143238280)) (node (lf 135802505322663) (lf 14362001424) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 139651667968076) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 7231754255613330292744) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13355786375) (lf 115457138711704186097745982) (lf 6493920523659648335884) (lf 13355786375)) (node (lf 3825524773) (lf 1144021518340046878) (lf 135253084520516) (lf 3825524773)) (node (lf 17114341567) (lf 9371765730346996776988) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745222795) (lf 3227941) (lf 129751902421006) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 1008918479804039244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15503909063) (lf 98967589650476) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3391829) (lf 96768029491236) (lf 1237015)) (node (lf 64325255864357) (lf 864785690750451728) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 7822284278442500816950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 1130531062973005892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 846763051944411276) (lf 98966985670672) (lf 7305739412282139934768) (lf 846763051944411276)) (node (lf 3825639449) (lf 8855148807692109463576) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 738675560167014408) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 6789077433839769534472) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1335429) (lf 16443547861) (lf 8781397851398063046664) (lf 1335429)) (node (lf 6509813785) (lf 819738699561877528) (lf 8560226095687728234544) (lf 6509813785)) (node (lf 1564861) (lf 105563317338136) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 1130534357481406472) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 109961364447366) (lf 17248952513) (lf 7231916387398939181068) (lf 109961364447366)) (node (lf 10920940896786848202760) (lf 819750800632234030) (lf 9445831958406169002064) (lf 10920940896786848202760)) (node (lf 9445602264933595545776) (lf 8855446047466539712540) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709958095056) (lf 1071941933398343700) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5435957261) (lf 3506479) (lf 8560117993903508357140) (lf 5435957261)) (node (lf 1450033) (lf 16107724912) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 98967723868206) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 828759098861748272) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 3228009) (lf 129753378816036) (lf 118208171532423)) (node (lf 9002857885867424759956) (lf 1008905279020367888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 7822338327135587500096) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1062963871671484496) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1409392645) (lf 16577650871) (lf 8560117987306438590472) (lf 1409392645)) (node (lf 303139) (lf 819744752848519196) (lf 9445804919216218685488) (lf 303139)) (node (lf 1548349) (lf 7084261378811794538524) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1130504670935449612) (lf 2056413) (lf 2056413))) (node (node (lf 42333143965709) (lf 3211529) (lf 8707800028486463782924) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 12080144436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926090784102505085681668) (lf 8264961087021922041886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509587) (lf 3522875) (lf 7674593214670058078230) (lf 46731190509587)) (node (lf 62125695672337) (lf 1143997876691730448) (lf 62125695672337) (lf 62125695672337)) (node (lf 1925323) (lf 8855446057362144362542) (lf 1925323) (lf 1925323)) (node (lf 16175145161) (lf 1130534360165761072) (lf 16175145161) (lf 16175145161))) (node (node (lf 1677893641) (lf 3482023) (lf 9002803832771928522790) (lf 1677893641)) (node (lf 101717107957927) (lf 12885426192) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 117661166649416) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991999184976) (lf 1130533264412213352) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1006706695) (lf 135256306679992) (lf 129751499767816) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 810734798842003486) (lf 8707908139066776682552) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7527055294175667142684) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891447050372) (lf 3375389) (lf 8781397854696597929998) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 1080969474624847936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670172895966150788) (lf 8855446048566051340318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130534359360454692) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3375433) (lf 140747555733526) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 810734797835190288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 7822320306140008218676) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1130534360702631992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 237595) (lf 3539327) (lf 9445669805729839185958) (lf 237595)) (node (lf 9076653869361651925142) (lf 16107044880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 139652204838996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 6051171642093026263048) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11208417415) (lf 9445881521099734106302) (lf 8559955859918876213260) (lf 11208417415)) (node (lf 3288653833) (lf 819749701120606252) (lf 8707800060372300988486) (lf 3288653833)) (node (lf 12819226783) (lf 8265006121918684200988) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745353871) (lf 3211559) (lf 82473304375316) (lf 11745353871)) (node (lf 97318524510375) (lf 1144026463994478659) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453701) (lf 8855301941074556616748) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832446984211) (lf 3424599) (lf 9076590807967389319204) (lf 47832446984211)) (node (lf 93091568025198314593337380) (lf 1080958476085461008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966988999) (lf 9371810780636921724982) (lf 14966988999) (lf 14966988999)) (node (lf 140203907735783) (lf 1130534361507938372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414155484147122316) (lf 112163272884240) (lf 8707691961886615994416) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 792718755695558664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1990771) (lf 9445408580458776805384) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335431) (lf 2023543) (lf 7231916385199915925512) (lf 1335431)) (node (lf 1946361873) (lf 900827138058944536) (lf 127555160834096) (lf 1946361873)) (node (lf 2056381) (lf 109961363914776) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1153006725885853704) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 2885787659) (lf 3162371) (lf 8707655913298387664908) (lf 2885787659)) (node (lf 11745468587) (lf 900827139535339566) (lf 135255500439656) (lf 11745468587)) (node (lf 1153027620096901296) (lf 139648446742556) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 747682760361295894) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 44533509398537) (lf 3424565) (lf 8781532965983954173972) (lf 44533509398537)) (node (lf 62125695688749) (lf 17047249022) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595131529) (lf 7379562416274619760686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 140748495257636) (lf 7895918115861830975622)) (node (lf 1499191) (lf 864791188308672528) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 117660629778496) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202545) (lf 16846225512) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 9463472261) (lf 16577896681) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 1400995) (lf 878307490923020316) (lf 107764488110136) (lf 1400995)) (node (lf 4094074925) (lf 8855148809891132719132) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415))) (node (node (lf 81000833945388945089052676) (lf 3244301) (lf 140746884644876) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1080971125167358006) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747322053) (lf 7822284265248361283614) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887))) (node (node (lf 46732801187861) (lf 3522881) (lf 9076590800270807924758) (lf 46732801187861)) (node (lf 62126769446929) (lf 810733698323546128) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928820162629) (lf 139649654702126) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1153059505128341552) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 7674674288259443916838) (lf 10330428896601853558792)) (node (lf 135802505339063) (lf 1080973869248479248) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9372026963314640552008) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225898279995991730552880) (lf 1153059508886437992) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 1543626759) (lf 2089211) (lf 140746616209416) (lf 1543626759)) (node (lf 100617059360903) (lf 878307491057238046) (lf 114362363281476) (lf 100617059360903)) (node (lf 4228309023) (lf 7379508363183486566428) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1130500273023090702) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 3522845) (lf 96766553096206) (lf 1171471)) (node (lf 8707709974640019669132) (lf 13087801408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12027736542807803314182) (lf 139648580960286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1153059504323035172) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136348821) (lf 3391821) (lf 7305658340891777351716) (lf 117110136348821)) (node (lf 12282388627) (lf 918821190502694928) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 117659824472116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 891820488761327684) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269907) (lf 107212584452112) (lf 134151559610406) (lf 1269907)) (node (lf 1515577) (lf 7084252369413516525592) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 78074452492296) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1122313) (lf 2105473) (lf 6493992581253686394892) (lf 1122313)) (node (lf 7046750217) (lf 918828892922937388) (lf 130855172161606) (lf 7046750217)) (node (lf 1581121) (lf 7527172387765978988572) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1130494775867523092) (lf 1827031) (lf 1827031))) (node (node (lf 26939175854093) (lf 3457321) (lf 6493992585651732906004) (lf 26939175854093)) (node (lf 131404458762415) (lf 1008923975214694486) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 87421443301523) (lf 3440987) (lf 8560118002699601379364) (lf 87421443301523)) (node (lf 99517816152213) (lf 819750793317302288) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 8265060179407863906358) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735727) (lf 16845946950) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014031999119) (lf 131954482479120) (lf 9445561724836340236336) (lf 105014031999119)) (node (lf 12416639129) (lf 95667712540696) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 882790748243132424) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 90169080578056) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597579) (lf 17114783987) (lf 8560081958509419560968) (lf 1597579)) (node (lf 6509797393) (lf 10201096216) (lf 140749300564016) (lf 6509797393)) (node (lf 2056383) (lf 117657945423896) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 698139315498287116) (lf 778323) (lf 778323))) (node (node (lf 13624254603) (lf 3227907) (lf 8560117989505461846028) (lf 13624254603)) (node (lf 15772016811) (lf 11677491246) (lf 135256305746036) (lf 15772016811)) (node (lf 680003) (lf 8855211861385427648542) (lf 680003) (lf 680003)) (node (lf 827427) (lf 891797948437413910) (lf 827427) (lf 827427))) (node (node (lf 1543675923) (lf 3473719) (lf 129752305074196) (lf 1543675923)) (node (lf 35737416622097) (lf 783709901133381648) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560226109437932765320) (lf 8855301942174068244526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 16845766704) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 3342701) (lf 9445795905419894161444) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 1080963973643681808) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750363153) (lf 9371954901322555981888) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 16846274670) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 10000375941) (lf 16577798329) (lf 7674737322161552801800) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 1008913529384468508) (lf 8560226100085774745656) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 6715389547731715719196) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1044920335097200652) (lf 1728667) (lf 1728667))) (node (node (lf 112710479093899) (lf 3293455) (lf 6125057700878335901710) (lf 112710479093899)) (node (lf 97318390243469) (lf 900825483422752832) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 891802896575283236) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235091) (lf 3227973) (lf 101165136543766) (lf 117108257235091)) (node (lf 132504104607919) (lf 918820090991050768) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947140) (lf 100067638165556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094446217) (lf 3219847) (lf 9445561719338782097446) (lf 101715094446217)) (node (lf 100617327796375) (lf 1080976068271767568) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 117661435084876) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 5460866824533992112136) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4765048839) (lf 70927023792239) (lf 6051171644292049518604) (lf 4765048839)) (node (lf 1035923583015338118) (lf 10940039198) (lf 127556503011396) (lf 1035923583015338118)) (node (lf 8523341855) (lf 7527091322972686172188) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1130511268139532302) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961448974183116652550) (lf 3490079) (lf 8560117990604973473806) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 13423108168) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503794375) (lf 8855220876281263800364) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 828753594659684379) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309074) (lf 3178833) (lf 9002758795676143108132) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 10603446288) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 13153894427) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537050976269) (lf 107212987154448) (lf 9445777892120896274470) (lf 33537050976269)) (node (lf 4362543159) (lf 85772107743256) (lf 4362543159) (lf 4362543159)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 81372987424776) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4899151881) (lf 70926084087873) (lf 8707601870102859120652) (lf 4899151881)) (node (lf 3825508361) (lf 1008900885470511148) (lf 129756331606096) (lf 3825508361)) (node (lf 96718788228421268288241712) (lf 8265060165114212745244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826975) (lf 882790749048438804) (lf 1826975) (lf 1826975))) (node (node (lf 44531361898505) (lf 3440941) (lf 6789149498030877360148) (lf 44531361898505)) (node (lf 131404458746023) (lf 14362894422) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985504407) (lf 3473761) (lf 107763145932836) (lf 100615985504407)) (node (lf 103916265447573) (lf 954858784151683088) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966907023) (lf 9371909859828724056118) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1071965573368102982) (lf 17114718439) (lf 17114718439))) (node (node (lf 999903581552459918) (lf 139651063988240) (lf 8560172052492199690288) (lf 999903581552459918)) (node (lf 12953526425) (lf 8264952076524132401176) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 936833943771676680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056519836713138) (lf 9445471630853560107016) (lf 9224480056519836713138) (lf 9224480056519836713138)))))))
set_option maxRecDepth 524288 in
private def p38513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a42f153d9846601041234c0387ce0f6c1f28c02a7af14a42c253d58242056a9e9c5bd111a1a52965c6550d1d1d8600d80bf25951d763b086ad0eb924064d78900920b24e448253d19846085c64853cf8dde093a9e6c5df0c894f2e39b8784a7934f245ef821f18454f2610b822519214f1e04d80ca83ff1054207867503fd0ede072802487670edc1d9842ca78b1d8c2c153c3a78628441088a04a787082c1118a52a78311a41e553bf8242065a9dec6ab0d5a1e129ddc8910d294ee6105822519a14ede31b8584a5870bac42a92c2a5b307549ac81fc91fb4b6447e5395824205829c6d38d272a418c08690d4a76b026c07853b38cee19129cec09b019d484e90892130f12483a96cc9c1138d333e0ea92d90c8930860a1939c97cf333c610821317cd333e1058225199d4d4e11a82638e32098a5eed353042e2f741028be6a75f18a49d753b18ce21a3c9d7c62d0b054eb625086550cae133a9d5d3ab0446308a9d5cbd718154ea61148225181d4d3e1128a1097b7088c50c41fd8cfe07f234bd34f17b51a5634b86290d294e9e32c935c925f273c2068939125d4e961d393a3939224764dd891ca743128437584cf0cba179c9554bdba73e2f6c1028be4a73f082c10b8c34a73b19749554be3a73a4e7c114821317c54e7e9ce8be50422302a9cec20b044a088c65d539b85a20b6414c80cca73322344428785260f11bc9834bd7844a088c6ce41ed83a607b224bc4970452089410f8bd6a72f19d43474bd3a72e088c108821d17a54e5e9cb8bd7040a2f8a9cbc20b042e30ba9cac10101ea42429c9c09b01994e460ec81d301994e3e2e287fe936326fc4d8538d8206043c08c9060a71708dc14c8024a7132c6c58c820916514e1e231848ca70b005c36349b38e0e135e24d84d690d70bdc435878491d323a44d2c9a513654e0e1a8842ca703011c0ae537f846a1c54363537d8ce216129bdc71500ca097a9bcc06126b54dde4df88ae922326dc48853759286257a7a8c29706053a467a883651d214dce19d8784a6e301842c24969937625a29b7c03d0999323e36388590ff219125e4cc8f17920814667536d889e11fa258c4990961250e4de8942a6d718c4321855e981b087410b8c0ca6d3018c0445367820e04540899090a1db06bc0d481b521d94d9658d820716494d8e03080670b091fd642c87f4a6c3126436784fb09614d7e294855ea6bb19c434747f58fea19129adc297014203c29acc12102b90356340847310e50346068800b01a94b1623592c4a6ab196c25b855e9063215c33c883110e1186e0ea81fc8a8f19cc9aa45438a86186c2a353578c921a1a9aac8571116119c439535397ba082c61b5351844a087c5ef534f844a087c1098bd2a69b36746eb887b1bb1125e24b8bdb043a302a24bc217044631ba0b2c52f10b619f43bd887308361cfa0afc15f001a059224ac23300761bb41c1824c8123125c2078494811f0244004808ea697018c047489d808e132244dc007113a226a9a4c09f0a96033a9a3c857103e21c431987fea68b4ad44be52e786764b9a9a1c47110e94d0637084c6a67f1b8c398533d846a097a99cc23526714cee11a871b04bd4ce61dc82608bc711b443745dd8bba178c3225337846a1c3c12f435986b210b299ac813109d4cce251850d0e1a13aa998c35107994cbe0238160a643074c990532d8242066a43ac85710e9248e4d28922a65708d412d532589424c92994c4a10466012401253278b861912992c4cf0b5613322aac6e70aaa131a737c6e70aaa133a4dac65b0c89231e4df88c6934326f44d048a1914226d22b7c5690ade18143224e6d9cde39b432253238dde012426548eb92f62502452c12308590bc645288ea814b076405242ef85e20bbc21653218c8a105c0f7531f8ae615c4184531d8e32098298dc23504c54c660938194a62f04840ca53158b6e1a3a956c65925594c4e0778308a623111c0f5530f82aa050c012530d827e053c012530b81de0a5c18441eb8cba07aa984c65b0bd54c1e33f81d501de07fa978c1d325e14c1642b867d0f0621ca981c2350e36098a980c43f09214bfe44288871b394bf649f88b7936e22da977c1d325dd26664db8998a5f7196464152f98faa1f5c3e7920ea5ef26fc49e52f58e3609824b5c9c512d525c64e088fc92df260c4b848a7914e25ba979c97113062482978c65f25df11040f652af8cbe4aba437c85710dd4bb649e89bf13194bae4d687b4a5d30a5c18249c38f6e26b64e189c5135105660ac84c30be522a645489aca5cf10fc24652e587f24aca971c42106194b8606281eca5bf08dc11c842ca5bb0a5c16a48ed91da26f449d52c9889a4b22468c9c111a14b6e2198cf4a5b304a40fe49159382245296bc4a5094e191296ac5c10bf94b4e1a892d1852e110c21652cf888a052495552cda59a08641118b3ca59b2c9c10e8bd8a59707b40f4844502c14b261a683a6a58f05440e552c583aa05fc0fe49858dd6133249bc9cf08fe22ae4558936913322644c286a8a5874afc43352c18306072295fc9cb121b26bc4864907938a241a95ec12100494aee0ea81fea573170c2f648d9938a236295bc9cd11bf260c46f52b5938a270a959c43d09194ac64e189c512654abe0e980c9255b111c0f641eb83a6052c0f552ab83a607aa954c73f084e1912953c52f0b05) (ReplayFast.packedGroup 6 0x52ae2988588a9531c4c27553758df21eac26b93750b51466e3d587992335529e29c9360a94b214c3f98850a94713d42779180a9431b9c265549f8c6618ec2c2549da2ca0a1c8c2549b850e459a3a2c9970e8952664488090a92f224c04854958cea4aeaa49c8850d29524632c81e8a0bf040c087905ea91f460c27a918ca91b018c045548b8c6617b2a43d15904da459aa20d44104ea0a1c8a85447a6ba19c4a3f5441a2d209b48ad53f18b0e4fbe17a939f8e2a4cf2970d18309de45fa964d15904ea4632954c88f012127161cb8198938319fc23992ba937f065c0cd846b137b19fc95d49bb8e3613aa4dbc70d09d525069ae86711281096e037825a935f216c95449898942521a4c1c037010d2606384944692f71e3ca20497789424fc24bac49b27dd21ae3e5886a92e708949cf41598cb605624b1c65f25c108fe117823e83c3073c0f044ad893212b2257c499095d12d624c84b492730f6496441f583a207d212ac23104a9136624d84d890c72154431486990aa21a2432c85510c9218642a886089b7126c26d486790aa219a47cc93911f1235e49c88d6918b24e4462495b93062602498c98312b523364c188cc914724c445148e39262238a460c931118122ce49888b2929725ec4a548bf92f622fa47bc9af11ed230e4d788c2922f26ec48b48f5937623d2493c9c1124d227e4e0889e92af27044ab4929938a24a248cc9c5123124ae4db896291c326dc47048b5937e22d21a7c9bd069d225e4de88968d532624354462792ee189a494c9730c4d249e4ba8626881b24a420649139256103244fc92708190d3e489834e800f227c0034897912e001a451c8a3000d522635e8758a847074ca11541180b650429eec659272d0f4e25183d2a79f08cc9e7537b846a4dea9c7c859271d26ce42b93dc80bf017c4d9489d89422272973c46325cd155625085549cdf1284737534189424d0299cc06f26714cfe387933ea55b074c95652fb8cae4bea095c1d702551ffe42c87fe854308dc150486d90ae21b2438c85710e121ce42b887284bb08d412e41e783a6079a0f4c1d303d107be0e981ee849f08cc127424d84660932124c2330491092e119824a8993128426444cf8942133a39fc85b0e7d13ae25184ea86b708e41ad45cf894e173a123c233048d07ee0ea81fa8403075410041f983aa07e2265c4a10995131e25084c6879301bc1e453438cfa4d0aa26c7172899500e0379402a83b01aca0e483188da20c206ac85701a94c0e0399302a647128499154878aa2132a12dc23504b60644078425f804a1ae412f54858b861832a41c17700494d2e0de934aa903019411a82f304bd0b66298864485a70b4c20982d8a8ff18b42c4547d807a51ee032808aa8f31de43f349798f121c8a17dc627081a0bec4bc547780ce022aa3ac01b01954b4e31489418c5a1612496c6e712810bfe23492d285f7260c496426180ca08d49bd871505f60bfc130547380ca5022479c93111e551c60318086a8df18ac306546d83e6025406e426184c20ebe1d7842ca8d703c41a193b5069202843eb82d6816f077405b531d8a52158a1e4c23507924c72a34c6770c21519e11a83bb0e320972a32c67f28c714a42c142ef846a098412f83af05dd1d8632f8760a81308d4a0449679382259aa30c1250c894f362f293cca8bf175c259c4990965098e03782350792098aa2ec6f909ad516611a9458a8b7039c01252f5846a0f2497a545987724bd2a2bc09f0c89502638c9408a8ab1ce432254538e6e1d5a9a1c783268551460df942ea89f15fc322544d894601c430584eaa897196c2f65449905e50e2a23c7c70e61265e4df89968b1714a432245878b0e18d42c554458dae175c403544383e2065a45cc9bd1171268e4db89a2a8830aa4369853d283d50fe0f980e0924b2714492840c919724c4465543d8dba1cdc3dd875aa8771a6426b5439846a4bd2a1bd42d038950d641783d08be706e404645ef8bde18ac2f954338072021aa18c43f059d50be01c808ca85b00e4045542b905e184a266c4a1099950a626b942781be509645e8946a84719740f4540b8c7618d4306493d927a26fc02f940a919326f446454158c7618324a0c4a10086505240ec94b128220721bfc2db0ecd0dce1bf8373085950862948588a83f1cd43a341fd83fa4ed2a0ec2f3266d506e35c86bb004950661d8842ca82f128c36e80430a1250562ac84caa8271bfc3b354118dfe135aa07c18703910f1e40f86c687830f041e3842c937314243984987937e261c354494192f626e2450c8a1128150369bb8080a81725144d9540987760982996c1bb2659501e14f842ca6ef4ddc49e540583c6058aa01c70f2671500611a8260a7ff11cc340861aa7fb0b0c15b842ca7f74bdc4a2536f92964dbc39153f98d7a1e129fbc2c70ab2033a9b7c97b13211856251850b26dd184e30986330c294fd62e18610a7e700f404553f18fe61bac3634985894226129f7c7030bee13621e9c71700ce13aa1e8c3d108320f4a9f6c037273922f64db88bca7d700340048194872b00240cb4391872a10441c853e98cee137430653e78caa4f96337868ea5eb01cc97a53e3830219ec30853e1829619742f653df8b6a19c434953dd8cfa1dd4436530588e24c129edcd49086210cc673419d806e021c00980ce8333067400a81988bc7)) (q (ReplayFast.packedGroup 6 0x464439b87bd0ead024e1708766800b462c08180db2316134402c80650e7613b4166870f22ea4cf4002809322ce11e42c38139232e1a5404887ad0ef2366a09cc05b0f8620ec8ca870309ae251c49585a90b4a1e94299918f01c31b74a29409389a23b02002c059059a1cec28b917f22ea036c8c584ed0d0a465c36b916708f21a148cb80650e1e50041cb933d05b6016c11a88c1128a251c4a488c7117a248c97a80e101be44ac10782090126000c002809507d641f41ae8037010e06e40bc90fb004a04e41b486c30d62174440a91929183016c26b870322f91b5e032870f267a0b6c02d830f118250444a2894725ee22f406f80930006025483e803729961b5a166d18d01b60b3402c4ec180ca4fc2460d16727de4642166c4d100ca45d49f8949a84c3179c26740dd8d6a1d5a06dc73b01ba4b848b288c11d823afc8c587ab0d9e041402c806509da45cca3991890dee1c8c4c6898b25ee22e446494a720f600dc2c3871526f60984a0082db072e0ee4894805703e6036c0498003000a4d840b985330a6e068c8c390f9059a078c06951738e3e0c3c8b948c1a316016439d871b0f561b3c082806509da0a1c8ba945928e644ac99e919505b61bdc97a88c10e454bd602b943ea2cb1cec8c592e102064592970d1830a2246328b2c73b01ba016403292e127e24592970c73b00b20194276918b0e36459c99e93ef260e511c8c892e1232e4c143428bcd16b6217c0f9919525ea44aa970c06527de464416d87930dea1b3c391898d1316263c97b89a11256529c3b385a720fa1cd4299918f058e1f5c3ae5185a94e14e408e49c5a5da1c8a02cc059218523ce232849280b345648c580590206461402d92e10e7613b4383805f128e253445e88f322ce0b7407094b1138a038297ec6d3012a00c415480b925fa12c2a5dc6330bd551b62f48160a88711944de49c583e2271412a52e1a2b2461402d918b00b2040c39d84ed00be251c45e92e1037a459c89582dd287d4b8602c916704da45d28c2d1590e76461402c92e0a7ef197ca6148e18a6e4d82451c6850b5108b69b0811da976169a06ed1830a1645fa02cd0c322b2228c9fb873b09da462c02f8947125622f44a288b525ee0164a21811d020608b4009800900c644aca3681f3299603742d280030d0a535c8cb422d9306021c83e8039016e43ea08ec4ed00be251c49588e1117a251445a92f7129a126c02c8231010a040c08e912b28da07cc06e80930006532ca6b85a50d0a465a08ec103034204740dc917521f600cc05b907d29ae465c342847b0b4a08b4299853703b653448c754d78fba1b5c29b94cb231e024c16380df29470b6c1a246d789621b5c4209192816f00cc08180950a7202daa21c51722fd4fde39d88a3230b14448c148a3a186510c39d918b0a3613b401e9159231a460c118918500b2126c02f8103128e25344a188bd1316517c8c794a3023a44aca3681f327ee024c06e411d80c606f44c1907d012a03740f88197277e047487d802f11455356373875691e323c412a545f8d961e743915443a2b2430c118873b0a16019c8c58059294646348bf86cf28be260c83e80f9294e510c49d88b928d9517e27681bd037e040c87d8033225607cc02c949d07ee2d4412983a101c2465445d883925ee517c8c9544389320254a538031127622e444b80dd023a510aa69c6550bd5534616380d0a99f1a0495d54cd8cae1572a65c5330a6e033c163918ea94f00c4a5349938dae12ca460c8c1132552fea5f80dea99300f4a63c6e10995531631a8692a30b1bec38391848e771cec04754c388824aaaa47c46503f11cee39d90c2a2fb20ec8ca4b558bee465239dc73b22fa2d52970d2e123192d568c5810316a9521e23581f8a8fb027c066544186a604aa970c27122cd232e01b808a8e77462c97090c311961cec0df918b291e1b848ba8587130251f4a43492d86ae04aa39dc8cb0e7600dc8be918b038a523c37084cd0996196ca4f88450bd9232e39d892d006e45f48c5806707a626dc4dd94a909d61bcc46581bf130a213a465c1a11195269ea20917722a609c48b148cba1f644ac8ac811f03e6463402b918f232a46443ce873507420b8c3b381731196269aa60c65f03d152fe45e80068e771cec86154b78c6a1a3a39dd18b20be1cec97094b6a97b0bd49bd54bb925624fa970d2e100ce26dc8bf84fb23191cee39d90c2a97319d40fd473ba316417c39d94b7a2fa2d52a36d07d28da44aa5aad4b1293a2d52a5ac98b0e4526162f38984a96307cc8954c2d80ce26da39dd3f300ca019c00b803d185a1b8426684cb0cb61284a5885870e121cc43dd85630c761cec363880b0bda06fca439174a9634fcc03394b1185952ce3408200a9631b844c08586985b462c6168067291d30b6861918b185a523aa57c52d014952b675f8ec10c8930b601e917d09d60f4c4dd94a90d56133426585290b1219fca56945122b243eca1183f7225607cc61683a1232930b661681dd20f952b60e285e7109d527633f81faa87750ec258517da93a018c8be89b7291a00e401b94af23155276031917d136e523401e92e1231545cea4e9172a2fb52b48c5948d001a00f401b917d007252be82f92d303d22cf483e81dd21f552b6a46800d00c652b28bec06322fa52b64dd89bf037a528e9649174a2fb528c8c284fb22f9) (q (ReplayFast.packedGroup 6 0x58e633d818103f558de33d81810c3558d6235818d03f158ce06281ee856718ec31a8610855f0acc20282aea84316bca105631ac5a58be59d820916a558b610f8213185d58ae519821f13d158a62948564ac4f496482384f324d9589633e8870ac4705241c842b188660c4c15856219ff6466413b915cac3f1b943ac961d8d7a2052127c6ed049d0c2e413867910e10c1e185841b060d586e33b817b0c2158660a59422abcf1114af356179106209c4d942b1852a0ac2b08c7772c2158560a585eaac2706140e4561188e221cab07c659259d583623f92b110c9582e233888b2be93ae644995b292273ae448956098e320972b03c5cb025558162318344ac072244aa0560188c61104afdc3ff2bf557fe43b956aabfb0ffcae355fb91221242afcc30f29314ade336845f10364adaafbc659111657aaafac43d07f21242af9c06b265557c6a2689bb079957be3b295ed88be19b443355eb8ce61a42af4c5310149579e0a481e6abcb165c97555e38dd2092a9fcc6b727f11fe63fc85ceabc30ee40379316abbf0c5cab855dda74621a295bc17110d24adc0fa55db87f61242aecc06f265523fe21b834d07b608f41b688ff0565575e3748248abab20a4438558f84a6244e22b81d1081a244c48e890d2b1d574e12982e4aba3223caab55cf8cb24f7aae6c65527bd572e32a9540ab93221c98245458a8a188434355c788821242ae2c463067e124aae1c295062e0ac2ae0c673110a1a42adfc6592b3556f6294855c91ff245c47f55bb84ae4f02adcc7530e9e1b1aadbc3e526d956d644695b38b6a1a524a4c461129152661ff9498aac7223cab15577aaee330aad8c96f0bf9558697587b50c4255844d555af87ca0ccc23f55ad8eca219aad5c351071d56a637384ccaaef55dc1088bb8ab4f4bcc1d35577aaee362aad2d3a310c9568e0a885ec8f5f26b43d755a18cb24ab4955803f017a04ec012559f8dd6132aacec71504b9566e33885b50d1d56663bc8304ab2f19cc34755958b8e04aaac9c269235556461ff848cab1f0e8c0f982e4ab1b561c167558b8cb255aaac4c467110e10fcac1c3ff092155deabb95831771561e374824cab0b05241c75583842636c2aa5c43f0676552aac0c5c30c1d55fe27386c6874b094c1d2557d868255ee447957987fe0242abbd56d1772081463e557582a20e3aab9c06b004955c63b292eaaadf173ca8d552f8d5e54baab6c659112255ae3388690aad30bb4ab3c90d123d557e32c955eaacb196463e556387f60242975d2eb10cd55864ab8544aabf224c9ef555d8cea4b12aadc34d04a6244caacc90d05cd24be42a881b069a24baaabc46107ea1242aaac3932aa7108416855518b8617a2aa7c41b05a155360ab92aa925f24bc434554b88c6124aaa4c6592985551e40d8864aa8b2244a9d5543869a2492aa0c66f0d2154fe21b864f016654f609b81e0aa771954348496f92de2732a9cd0e503e6452aa9bc2cf2a6b0a6c3ab5533808e5282a98c1dd222554be35e8756a56711841f692b2aa5b0114123552b8dc60922a94c65925dd549e12482470d56002499e55258cb207b2a91c46107e61242a90c469075e0c32a8fc6e32a3b00ec1254c2d8a2230b2a8dc03f02c6074c0f28644a57b01a495e551982460d6a180c06b0601545e33d861aaa2b0bac4868912aa2719cc43849938bae264a760c06b1d81544649288fb0561543e3e28730aa1b0104125550b8dda0922a84c7090e6126e637089b8a9eb1bbca7a54ed808a53b2a83c67b25755416004824caa0710b43fbc7f706b5501601f9404aa031bbc024943ea9ff4cf417f9400a9fb01143768389049953ee4b685f8a9f3010c264473d8dde012426742a18e7a0a82a7bc383049953d602484cca9e70aec21654f18dc2144c4c44985808e26124c4c0431311513e2bd944ea9df24ac45854ed8dc653ae1c0824ca9d31b6c25854e78a261cc2295c52b0e7d53963868730a9c70d441e742ef80e60bbaa70c7df0695537e28484caa9bb0ad4216462792d2189aa6dc6ed049953663148610a9af110c96e54d182f604aaa23c03b00ca511aa65c6e304954ece2e193b2a96318cc347549b83ba2ccaa23c70f0dc650fea00933d049a0bfc12554278dde0932a12c43f091a4fce20d82d4800f22dc00353f183e62d5a9cfc51925eb1f7c39852e1807a145404551958dde092a8c9c2bf0495462603181bd010d461e01d8246a2fb019c9f9517380c606e404351658cee1832895c0670a22022a894c67f0c3543ee0a484450acf197c95545618ac218b42b350f98eaa1f9a83dd35f0a5218a42c1430186021c5498d4ec186024e7a5aacb552255268e012818901e1001600290c292930fcc246492385b64dea463c461091d230601885390f4d228e48089128f4f169c4b0895f25ee250ca1d473b80b6504417094268daf0d441c545a98e324cf21f5c6330c76162206dc43d0719024e4c6872280b3204c40884ce800b462c0818059000a51cc06d805b00ca1cec27680930e1e500c8ca933d22560b6c1f5409380b2036c03280930e750fae97a942512e90b369b784d6827318e432185848127016c8c584d109da146c8c686f909ae251c4a1892b1316517c8c786e70126465c3d388a28127462c37c805b09ae250c4c5945f231e251c4d1892b09a24fc48b387ab0e46169c34d85330126) (ReplayFast.packedGroup 6 0x160a473c6b50ebd225e3878730816b3c7405a8f988fdf044429c8b6a8dab0754abb40b594d2105421382d50fde29ac6f98631007a00e432185651c760aa405a853d14ea3a1a05ac63f0c6200f401c85eb0552009c7d68e7f016a3d6c7c78cda816b1b5411782a90ae23d5c13e8f65016a08fc13c836b1e7221147b840b58936239447388b70aee397404a80f700b602d45b6812f112d37ce5358e0099c7025407b80b899b704445b54a7583a639b2535ca6b0fde0a2471f87091c7e105421382d504de09ec1428e251c4638b4a0086e307e20922535c7ef14d229ac66d8ce314ea0a242bb8e6694eb0a2453a8f65009233de13d8ec694eb04242798a7499c715c41448f7899b7190c318856314d604241548415084e0b545b5853b05123e32535c27b14d601dc7b482a914d2105421382d50c86075c318863f03b24ca402286e30aca0a1466d964b0be209bc7738e751e0614f42eb8cf699b709bc7704a6b850a1fbc384810914d2105421382d503ae0764760933d28023b0c994952b14d61db499f83f109da396479c8a758a7a4bf2535c011082a108c02286e32a564dfc4d7880d071d26be211863f2812390a3f7ca69001e004420a842705aa190c31c841d0c62108c31f89af14d60c14671827b05120a1466d87ef1d9a3ec453a8f4c99b7108c31f8e231c7e38b453ac6e30e1e502472347ef8c62190c53486390c7e26bc213841d14d60c14671827b05120a146f985650612009c0078011082a0b5408487ef14ea14f466d4a7585522daa3f7c7ef1eca1b4c4bd853d09e626564ce88eb09611fbe37f849b05521cd43878dfb1d6e3ce437186d312f614f4363899514ea1fbc44c4dfb8e1e108c31f9403281237ec3718e478d8e390eb2587fe9bf718e4268863f0c2e3af474a8ed30a7a17dc67c4df3801e0044211863f00923b1c7218eb699c7109c20e8a6b060a18c431c86430c7e26bc534800f0022108c6718dfb09523eb413e82791c0a37cc721c70f0dc2502436388450ffd37ee6718ddf0552105421382d514d229ac723878f0e6a0b6c32186310aca37dc4bd853d132a26845b594131bf5338e534803d082a109c16a8e471ec2109c20e8a6b14d200ec72186310c8600f42b280390f1e1cd418282db004e105416a86390c7e338c711897b0a7a26545b589a102221d9c8c586ff263e52b2671c78f082a18c4211863f04fa09e4747853d1c7e387c71688451c9617b41c985d706d6338a747c6d30e6a074c6218747132a26744cf89a111d60bc43b384b5047e1bcc37e8137280239ec1dd8e929c8f190c0e986311c8e3834154803d007215947b68e8f0a7a39b26fdc427083a377c6fd8111263e37fa7d6cfad009200f46f34fad9bee00ec75e4f1387724faa66dcf570ae63e3a53bc1d703aa06840d981a51d6e3a541dc819494d729ac53b8cdb1e253c9e0238e709e27379c7b48289267a1c3c7634cdb94ee29ac7b4827b04fa4cf43878e0494ef29ac53b8e2304fa099471f93371c4929de318864314d200f42b28415084e0b545358e43007a29dc66d8ebc94ef00f413e826514ee14f47b293371dcd39b60ee8c4294d718c432181d903ae4ca42b28a690076105421382d514d6377c1378e25267a1c3c1448e3e94d70aa45358cdb8a7a29de66d831b16d529ae6fb826f1dce4cf438782891ec929a620a842705aa29e45358415084e0b540eb841d03b229dc7218a69060a08d4545802494d3390c534425f846a097a534ca69150a190c0eb863903b239b411a80251d97128c2c64e439d96593c7214ecb854a0aa47654e6d9cda0b8416e8efe9cdb190c31c86310c7e394416f8e6c950b07640ea80f094ef29ac20a842705aa190c0eb841d0c6207640ea8f271c523cb47598a77055615942508025046a0c1476d8a6905c603c472a4a6b882a109c16a864303ae18c40ec8a6b1e4e38a45428eb314ee158c2b284a1004a08d476d86bb0d6609ac79087c529cd29de75982ab03ae076453b853b0a7a3c6c78984a1004a08d43598edb09961454704c2691bdd2a1620a842705aa29e2535c415084e0b547049651083a29ac1818a6b0c86075c31881d92c9a0aa4534831d14f23bec542802515061f142b18fac950b190c31c84a3150a1f142c24a7983ae076453c56519c12105421382d514d6190c31885770ac63eb4b26ce2504ca09c471194cb1c7d3eb60eb81d9055229dc7c7853b26523bbc132918a94f3092c11986b1004929de0eb81d914ee29e40124f8f9f1e14ec29b8e309f1f38e429e8f5a9ed33da4132827b1bd53da6757826f1bcd3bee77d827d04e23aba77dcec704ca3bda704c415084e0b5453581d703b23bec7b48025046638227b4c415084e0b545358efb2c9a38261328eca94d7190c0eb863103b208d401284a10d6215945358e431c12092c7654e0989423da43588715054a29e429c8f8f04fa3eb43e2827b0e6214647044a6b8c62190c250856514d60a9c5454a6b8d62128453582a914f214f41258ebc94d7092c7114a6983ae07645358a690049593e1538e22ac9b1ac4125562d845258b2b25c38304911d363a687510d8d592637386e50bd1591e11b82350605028e32e80a30136191420b81ecac8b16e425d8524ac8708841138b18ac83062c0c78024ac7f1284252855cac7b11ac33d81910c35366633186651b3158ee235817f03f1)))) (q (q (ReplayFast.packedGroup 6 0x22cc2fb808114fa33e453b80251e4e4daa04bc0531e3a1cec7c792fd000e026405c81d903ae4ca47ab8ddd0052073413782851dd63cf4387933d2802500ca7681df05b60e5c74f8e810f0e025a05cc73b1e3a3e3c97e8007013202e44a3892b04de0a1417d41759eda05d472e42fb8b4e1eb432186390b0616147608ee1108e3c2a05cc73b00a63c747c78285017105d67608ee6817302e41378ef300aa50240ba41df8a3a4cfa0bac4d70e063e9205cc05503b2075c99480291e7209bc77080b9115e25840408175127e22dc6718e591d82077c7a64175834207640eb93291e72075425884af0d32174426c8e930bea39ec0cb81a51d3502e697b943a80a73c7439d80b525fa001c04c82a500a622b44a18175017202ea0efc7990b4d02ee32186390c6218fca568eb700aa02eca0194091d2a25d47694175850a3c720b9c737025f1eec3ac40bb80be3aba05cc2a30c86075c31c863103b24ca42af80aba87a160a029cf1d0e764bf400380990156015402980511dd63a7ca01965e81573c7415280290e763e3c97e800701320204137828501563bac75f8f3d280653b474f81a51d0102ae78e8329050a09bc152873b1f1e4bf40038099016a075c0ec85a712be250c26b86f30dfe02ac25093291d5e3b345b98eb681573c7497e873b000e026405a86430c62157c28e8da70f763e7204cc64303ae074c31881d903aa38fc7028f8d1ef200a47c784f70936015404c80b9054a3b1c11993290abe147c7b28c7715b62b740558025008a3a2c05d88af010209bc14281a1034a3bdc7898f4681774bdc44d812f095d02e671f8e051f1a3de47c7809900aa13dc014864303ae074c31881d904f63b1c11993290abe147c7b28c7719e62b74012804504823a2c6a68131026e02049bb84ae8133075c0ec85392cae3d92003d2fd1e3a075c0ec86d51c0a595c78e92fd0e761b547c680071f621e647028f8f1c7e07640eb84a31b5608d401280271eca13f429c827b1d8e011474580b901323a9205cd4592cc1026602881a51c19025e028811f034a020445788ad11624bdc45a88c9122212c425780b9017605d40b983390d3a1a7c2ea85d3026e026404b81df0cd611441a782fa800f3c7439d92fd0daa38147c78f8d1c7e07640eb84a31b5608d4012864303a618c4003855f1eca14e413d8ec7008a3a2c0ee8b3e800f02d439b92fd0daa38fc0ec81d7094636ac11a80250e763c7421384150dce4ca41678ec7045e0a943af80471d1638147c78e3f004e074c29984c30b02399c5b68b3313c6013c04a8ce3025e001a36acdab0e7602d436a8f898dba1cdc3dd871b0c8618c44dc855f0ead2dce11a95e08dab36ac39d8f1d0c8618e4318863f16e6157c36a9459281218444db8e011f1e3e247b08e3b1f5a3e72706c5a729de020236acb730daa1cec7008f6109fa3e2236acf1d2cba1b54321873b0c622dcc2af8f1d1bbe37fc7068df702223eb63cc85390e5e2efa70bc82f079d384e41f861096e73c7439d80b51b56105421381d903ae4ca41678b7303b2075c994827b1d852dce28489bb03b2075c2518235004a12a438d8ddf1bfe38347d68111054a50e44dc87cf2c2e20bc70b8b7310be384a6d5cdab1c01578636e84230c7e1cdc3638845107e1ffa6d5cf1d04de3bca4d7c7bb0ead1cee78e92fd1b56381439d8427135e10742b9830904de4cec77b473ba5fa36ac7028f1d1c7e26bc21381d7083a07647bc873b060a595c7d88f790dfe381408480291eca13cc02a81d509ae0a144a68f47116602040d081af03523a2caf08ea4acc30a147a34f139e263a9239dd2fd1b5638144d78fb11c7e3c74b308f6509e61cec5428e66acc33c740eb81d92caf4ca467b4dab9c0236ac4d786430c72595c386858cacaf36ac4d780b50fa21b74b2a850d0e6136ae20a84271b560b3c05a87d1135e1074b2b84ed267e0c14542565b8dba037439856578ae607640eb8415084e36ac16793292cb226bc78e841d150a0c14387965b2cae01540288e9f2672597e1428f3cacaf3d843879657115e4bdc7d0964f29da59761428f42acb71c3ca0081d70c721074211863f03aa211441b94fd079e18340e58196acb300a40168e30acaf044c040828503523a8499c8f42993733b462082091935595632186390b195946b28965316ce0c5c5d6565386260c845b7565196c62e0c1968b78ac9f264c743541b84f60a1475b4dab816a1b743e8875d0eb21ad46d549af816a1cdc3df941b135e1b743ac564d9eea13cc7b054e7805600a471149af816a506c97e8f1d1c0a1cdc137827b050a3bdc7638f47046a1c543748a79135e0044363541b816a4bf42138415059e539c3df86e9283607640eb932903aa15c42909576a8530254a1455098aee0c0aa73c709016a1cdc3df8415084e0b3c3748dab0ead506e0ec81d7265213b42b894132a123812a09c4ed282613cca848f78a82713b4a848f64a5fb3c741448e009f1f045c0848e389ee3190c31c85828e77025407b873a9e07016ca1444d980aa1362749c1d703a601140ae4e8f8942128c2904e7f9d6609ac76d4e758772067ca2c860c9cdb1b9c6fd4e4b85063aca723c05500a6014478b8edb28b23a62721c28b05063c3ca758eb29bf7153c2654df383ae0764a0d4dab8b561cc266dc7bb28a529ae42f8daa94d3190c31c87090e1a) (q (ReplayFast.packedGroup 6 0x74c0ec80cd01a201041684b6989e6135a56dc1d703b208d40398024950b190c31c81d903aa03c417c858294fb035c2c240ab83ae07640554a7980de29de1dc932a94eb53dc1268a69870217b2520c72325da529a51dc26b1bcd1756135918a816f074c0ea85d503a6075405b49e396b6080c5a148c99e6a09bc78548af9e5a09bc77f48ad9e4213e478b47ef80a6019c04c47ad89fe3d8239dc07326751b5648089348d3f5024308469989ea4dd22eac5d5166208545a145d58442081c5ad45d38ba63b6c1448ef68ba709bc13b8f2089b334a46c683191db612be1298d7485f70a1477042a5802e006438495e0845b1cdc38a841d08461b745b9937f10460f3a0bac6dd0e6104be003812f1c52041c07a8def00c23952097c113021a04046ef80611c3502e60e981d513b6277c10389ea816f58c45d540b5aaee02667b08f9509e23dd2029c6e7007a14546fd400781323c74097800702ea00e401d80b71e3a09f47118e71082a109c003803b059e3c7408681dd00a63c7405a841503a6107405c8b330faa0c942498b3a82eb02640038f1d03ae074c0ec81d5004a1ac4043822d066205d451b820514ad08b604381d513be074c4ed86b1040e27ac0bacdf3082a10749728949049a500477d40b7816e026478e812f846608d477d40b9800e3c7421381d7082a074c0ec8b4513b60ca40128b3300760b3a05bc0991c7e014c0038f1d03ae074c0ec81d5016e009404585ab0b6616c405c89db13be08244fa40b9866a29040578ae8816f001c04c8e3f1e3a109c20a803b00720b3c7638e8b054a04340e9949a8133014c00380b50c86109c31c841d0dba1f4428c87310e121c3c3868305150a1632029c0b50132014c05b80b9095e3e3205cc007013202dc02987151e3a02d4a0080b90dd200ec126828707e23d0205cc0b7045a3c7205bc007013208d41a784d9016e02e427a84fb1ead02e605b84d90132014c38a933d05b63c7409781110ec6001c11a834f04a202e47ab81750df2016ca1440b983b2075c04c823505f6009478e812f0222190c3188007069e157c05c42fb9e3a13643d580b50132001c11a834f00a612bc0978111230a0bea05bcf1d09b202d404c8007046a0d3c02984af1d8204bc0eb81d90946009401d803905f6529c49f88b704fa393c05b8e7085f700ec17d44d9816a02643218631000e08d41a7855f00a612bc7608f1d025e109c0eb841503b23d9429c81390946009401d8039059e3b1c74582a514e912be76086430c7212ba097c09900a602d432186391d8204bc71f84af9f121612097cf1d0132014c7608007046a190c0eb863903b204bc01d802509461612097c27d1c45014e0978007013208d478e81d703b2014c7c68f710946009401d822d84fa462a029c007013208d432181d70c720764029803b0459014e78e8007013204bc02986430c6208d41a7855f084e105416784d90fde0bee7b2827d1d7908b601281738946160a029c2a3012e0bec11a834f02e6014c27d8e3f054a3b1a029c235069e05cc0eb81d900a612bc2518025004e136408882a50a723b1c8cd822c89b3388c13e8e3e825f190c00380990c721c3ca00812f0b050bee71c82a5231505ce0b98e30825f10742118c2d0a22023c1fb81871c2d02ee01c81c48133001c78e80b5084e10540e9841d0c62075404c80bb059e04bc17d83051ee23bec36e8a69185a144439893e50f9e124c26c8325187a081c64c44d98c8618c45498d171a3a0d3c2c8855f1a310bee78e80bb05f512be32186390c6218fc71a82a5295904be05d8f1d1df604bc05a8f1d000e02ec20a8427059e3bec53486dd03aa074c20e86311ee230b4288831906221cc49f287cf0926326a1a7c1d703b2128401e802485f704bc77d41df97662cf40598b68825f02d439b8415084e02ec16786dd025d0736360875e82e70a9475e40bb813207640eb93290c8618c42af80071e3a02d405d8e2500761ba41368087049a0ff471640bb83b2075c119803b004a4ca47b08111017314e44f740ab846600ec01240999dde38e40038f1d03ae074c318863f03b209c4132826d1f1a462c7a08233265200eca768495004a3d6c7428f910be2175c0ee8a3a812f00ec53c405389a23dc2003c73b00a637fc0038f1d0c8618e42c1858504de3b047774053816a3c7497e873b000e026436e8643084e075c20a863903b2014c29980971f1e02e42c185850f7650f4167932928263b04055853904de3b9a055ce351c4a1c1c05540b983ae0764a7393292cb102ae02a84d704de09ec142894d1c4a388c71688b329da500c0408e1f034a388204bc0530a663c7497e873b000e026405a8643084e075c20a863903b2377c29c8df726520b3c0554053816a3c7497e873b000e026436e864303ae18c40ec8053012e379c994855f19b63dc204bc0070e76190c31c8583082a109c11d82cf1e3a02d497e873b000e026436e817280a702d478e92fd0e76001c04c86dd084e075c20a81d900a613dc27e8f5726520b3c04b81731efd025e32186392789014e78e873b1f1e4bf4003809903ae07640298e3500aa09bc13d8e251c464ca40ef96591c621e1c3d340539e3a09ec02980291e3a1cec7c792fd000e0264321842703ae105431c86310c7e076404b82cf295a01541428f69283602ec11a94032812253474a86171da6) (ReplayFast.packedGroup 6 0x4e600286430c721b7409c80b7000e3804152870b069e0bec039806b084e1cdc3dd81750eae16ac2c24427827202dc00380051c020d3c17d806b00e659521a7c83f054b109c09c80b7000e002436e824d000a38041a78f31050a09bc7a98f07054a1c3c1f88552884f001409c80b71c02001c03782fb054a001c03886430c7201a42c6441d87e20ff40cc434f9d420d3c211841d0e1e0f5431c870910ea04e436e80b7000e002412680051c021c3c17d838329da1c244578427083a0c1438686310c7e1ca442383fb0bda56a4464964d10be13621a7c139016e001c00494cb0dba093400c80051c0208cc31c841d084618fc308834f108e0a941c188710ffe1b1c3a7817507e2154c45788c910be1ad40368ef304de0e8478b85f71afd1ad600384e100e9154e213841d00d60c2412e434f8dba04e405b80070012093400c80051c0208cc213841d084618fc1e782fb00d6097418487370d8e20343ff42fb869e0bec76d434f84de09cc787422d89c2147205bc041016d04e651d8ec304f63c7204ccf691db6382475940279f32009c51d809902723bcc1348ec282731b7416087d30d6a0b0463b804f00821f4c0ba875d0b564daa04cc0991f3a1c3c9f782f5003201bc116825c813318e43b1869f0272190c04c850d0b11026609c86430c721d8c2c6404f809231da013cf99000a009c7008f9504ee3bca013cf99069e1ba416080992c9631dc0248045004e0104002855302723804750804f1cc51eb64d28806809f013c7ca8f611c763a1c7d087ad01e60694a06964e869f0d3c51d413980d604e251dc0051c010d3e1a78f948aa7075c31c863f03aa01bc1e48e74869f0a0c7614099800a38047ca828b1e85025e04c80971c0902e645094448133026477b82691d8d026613b82831d5d025e51d8dea800b025c00280b90aa60754abb869f046a01941a78099094650e46d58adb0072023c542c18703891a7e3e9870f02e902e6779809701720c3c133869e8aa702e404b8d4d0aa63bcc1338ec28aa702e431c86310aa6128c2878adb0d1e00e40428cf903623a1a2a9c097297a0194b2a813983b2075417980f0817300147a14097800a109c20e81d5150a025c0308065060602e474d8f0f1cb23b8408081f305ba2d3205cc097000a108c20e8a8500ca0f2c0308009082a123409c80b903aa07cc5e4812f020604042a98f1a97932d4c1ef8b50817339441368e54816f1ba4165824a812f001c01b8097083a001420a848d03ae076405c8025046a02dc64d40b9883a001420a848d179202e251bca37040e085451f4a37946e08245664bc983a607546944a8583ae07640318007006e025c5428c9b046a0d3c01284a31932154c28d4a8580c6001c01b841d000a105424680b7816e022a52eca57144e088452e40b783ae074c31c863103b2075428c868f016e2f24542802519b6297234fcf1d1a9a3b0a09cce9704da099c74c8d4d1d2902d628d808a800b18e431f81d50d3e06f409c8005046a50241a786110fde35d44dd80b49aeb08d40eb81d303b207540428df3004a50041f980b91a53336c52b821d144d336e1028211146d2f260e981d52c5a02da2a9c55327211fbe38780ab87ee5002002c69f037a18e431f80050156384c61640ab8272001425180ab0fdd2a160e981d513e6014e51e820514b5001609c81d703b200145e48cdb00a64ca45428c9a99b704e40028bc9193207640ea80f1084e107428d8577060a35343f74c9983aa022cabb803d01312f2609c80050d3e2f2441f81d30c7218c40ec81d5011603c401b9343000e1f4c42383ff0d2202dcb16934d1f512f2600281390d3e18e431881d903aa14643478a8501e23dc43bc8783108e0ffc0e981d5016e58b45e4934d066a3cd2002c1390d3e190c31c80050b0a1b74213841d0a321f444658731000e1c241ff830d0691001609c869f000a02143f78c77012e001a3f7ccdb1d85001634f81bd0c7218fc307813903ae07640ea95770132014c9948cdb000904e634f81d5010655dc030806719321fbc09c4c998c72190c694469f8c8618e464c869f1b1a0184032806700c63a5c74c82711ae9363634f8983000d025e16580968d3f3534761869f1932190c31c806100ca019c0318e9704d635d67528d29854a163234fcc991a5235d46c6869f077a18fc9f4808e8d3f18e431f8ea504d61a7c74b4d8d83ae18e431f81d5032a3a941358e97281250e430b4d759306075c0ea81971d4a38841358e97046a52f4a04834f1d523aac74e86fd1b563a7c6ba84f126560b6c1798d8d1c9936aea5e86430c724cec4dd82f30a1e16226bac235069e3a74a5e8e9f09e235d4a40933d1c9a0b6c6c6c09501ea3c0a6bac6430c7207640ea825901e21632694c1d703aa20fc69481971d41353601d8c769a5318e431f8d291a2e1832694c6390c7e14443064d1997a6346268bc7d30dba539264ccc99001200dc00380390c7218c4694848b0d22345c67c4d298072074c0ea8bd31a2e34669b28b189a2f068c7434cf983aa074c34b938899e7075c0ec86bf0d82009266dcf9504d63bca64ccc99010e190c31c936299373bec73f8f208d6b1ad43ac4c99811e021c28c80651de6326463b8f9504e23c7264ccec304d63e5263bc2c12bc530f637694f6971b1b8c97a4981930216325b2cb6501662e325b9c427082a))) (q (ReplayFast.packedGroup 6 0x173c32248738cfa209445e8872a7f34fe47e7548386ee10b2a22c17f288a326aa2dd1bf202609fc8b04fad8cfe186c7d692baa88b0f3c38c933d00d607e2a1ec25307c6400aa1dc35110520f32a14c5a11385506e031819aa82724741d4540d88ce12429e7d56907494f16216806926b54e46006819aa7130194a005385802603329bbc82919ed4dd63348e30a6d70a5c8ca52d188de4b4271dc7531c7546562379194a6cb030c1674e438eea390a73cc65d1cf14d8e44c94b4a6a7032432f931ca68f19ec39785b309ba148c28d803d010e018c0759343a93e183a99dd60926064cac0378612a6273ffc135905aa5fb05b440d83a8a5eb4bd40cd43e187c20f7c60252f586a604841c543e187c23602976c35307193e467c88d80a33710841c951958ef24c4a3a5c41906a61d261db92ba8d371d2c34d8748a32706040e2518590260e4287cc81302a20e427e7c711106522ce7a988b3072139562218e5507153ec639785229f5b05dc1db4f5788e63d5a738c5290aca39c4a7a4fa5853e3b4a7d0c4dd0a393e7620d82d69e7b1dd479e4f9184a634c27c7c06100d2070a7c6c18509c6184a7c4c2391d8d21be19e829708e21ddc4378ea90e324ba27bfc77701a93de60c0837a9ee3216c14d842c9edb110c121881107190e7e1cf82e69ed305f4a414f6580c2022a7adc877105258927abc3b7299d3af60648ebc9ea7090c40883908bc7220c2f14f478082033a7a1c3430fd13d060bb9594876f03ac1db4f3d8cfa21ca79cc1cb1e6b52340e24f318b864f82796c0ed28b53c9e0eb835325a13c86172840b07593bbe0748eee9e3b09040a683909e37054cb194f178b7243e2789c24127253c3e9da800927393c2e16b87d7059d3c1e037933c9df71a04962464383b2190c2c1858909c203c277bc14102a60092740c65b1d0134be18f83371a5d3bce210841307193bbe07180249d9712947654eeb8c36333c0cd4ee786aa1ffa05cc0b913253b861c6838f008a092a540ca7f15021b1a76dc355101a4d1a769c52f0e7d3b1e1a980249d8720444254ebf8e5e1f8a75ec65f03dd3ade0a080249d530c1475483089d67010c2924ea5a5563a940f64eaf8082532a755c041278d3aa603594009d4b00fc0674ea183da4aac01f939c9d3f220c64c4e9d86aa10b274dc4a10946146a74cce5507253a5e21692df05361b1a0b9c4a502e53a564c5894328213a4e221837129b93a2e02184ce9d0f006c0cd4e8580ca4caa740c4b70ab939fe1b8842c9cf71a0423988749cf3055c0f74df38cba37ca73ac7630f6939c62d5931c9cdb11ac2164e678082464a70dc4451c35398e31d855c9cbb05442f74e598d8e393c12c83cc9cab108416b4e5185a60b5c14b83489c9f208c41686c69c9b094c8dc4e4b8ed61dc43634e47888a4aaa721c5b30fd538fe33b85889c77110c19e8243052e0b423b9c4dd0c251db63b687730d8d38e622e95de918313bc4604cf990f633e271ac51928f51a6608286988147074c05142ef8e360bba3b0c00b0ec138c622e95ac95b7198c96a48af8dea22ba284cadb0a11174e10585d29c5b0c7cb294e298b96586a712c5c32c29388e11496429c431114ac24def8cda37ba6f5c4591bd5188e3388622904b19f44124a3b8cae28ea458c0671161387e01a94e893731c344dc49938066264a70dc65d2a99385e371824c92eb01744ba4e1388ca52524b1c1d312c5383622081ea86f719fc6ef412386f6048a130c6eb04c12b6e2518ada9c1301248ca4e058a2e53224ddc073137537fe02493ce9bf71194b1b4df78cea1a426f9d2ab03da026c9874def88be21926f5c6692a8d379e339846d10e116ee32b85bb0d19377e23780ef0401377640985ec9b57111cad04d8d8c5e07ba6bfc829079d35d671e8e3b0c8935360c894868c47195c2d6868c873f4ad443388630c460e7c4924d298b1218b43464cf988a61d9419092ea99ef1a04239887099b7204cad14c9b82fe11ac1e54c998eea035263bd2bb2aed2f261828309013655ca5b4c4432aa60e32412c77f104a21b251dc5290b5a158a4bcc827109925362da868c928f209c43648c980d64d4a45ac8b50b1122f63bd86c6917716bc98e48b5a76a01b42c1486f88e21ddc43748b3901a1b1a1e3c825078d101e0a0938a875711cca5943a98756101c1d4412382461fda458c50f119509860238260915f1b2c4bc45098dc21424a6f8073099a26dc456c65b0a524eca3a7c063024206e40cd46b580ca1c64a8046a59fa209947e745d38406083c5a145538b564f5a283c755019913663e88756884f1b743ab434f80324e1217dc2fb164204cc59b42fb826e04d458c42a58fa205d209cc6cf096104be2838e6c8103141c014c54f2645009e7cc8027027228ec2e98081016e001c03981391476020405b80070ba601ac01440818102392c7904081851233da014ca3b0c8618e42c687370272108c31f85d30e2a0a9499c812f051209ec7bc8e671d4a3b1c24d805501fa1ba405b80071c7e00640048029012a4dfc126824b07020e0c1518e8b0ffe069408f946705b6037c45d88bd116a226c4a388b119c61a945b480810a663d942769322825f04e415288ad1d323c5c7908e4705061be475984d70dd202dc4a68007025e38a445980090052020472181a51cf10a96152828b05123c3a152d6611e41) (q (ReplayFast.packedGroup 6 0x24346e088df1396166c99d81f510d2059c40b839d0c2643242b991b6a57f4afc1745575902655d2492d73d07fe24940488cd1040a32442209604994b32941028c50924b5cf41ff97472e7a1194afa8dfb1bae124421784411a0a356c6488d811ba2073c4928901852a2402ba3d6712e7b5cf4ba1574582e25b82ba1cc2304163342b9ed73d27a15d065ff821718b52fce628821717e53016631821718095cfe0c2806103910d8601b81c086bf073c1af836103c13af62238ebcae7b23ccb9dd30706895ce62329582ae6f1194894573584d6411ab99c4592d415ae621f95569bff542caeb93d91bfe54b4b5c5605ac0a1242b98c01502c15bde23096f6ae5f326c179963aae5b0b8c8d9572b818a07a2b94d30719a15c9e0c8837a80eb13a403a572580864e72b91c8210b921832b90c821105656e2b8fd6c12969564e1db959300495c762e5812b084a1912647c717191d227e14a8437113d23ce22088f2ae37002c00d8160ae33030c0f75717905e2132b8acdc11a0a1d0c6eb57138cfe074c96f865f12c614a46678748ae2315dc98e570f8dd21d5ab86c01d002e03c27adc46d1eb55c2e1ee83a6aa871154aa15709ad320f3ab83c03f02b51ff63fe85cb06b55c163bc87e4a8ff18a4a3f47ff88d24ba22e6c5cd0ffd4e9622c96a1103605b49d255dd88b257741d6564788de03bcb23484b902a212ab81c01b001a0332b80c01b01995a8633496a0adff1d9495b56fd89ba148ab7dc7ed0aee1f92b7cc82f10a15bde1fa848eadeb1194980559188ca5642b79c03701995bc60609640addf05b4b7056ed86ae0f3ab75c81b12715ba63b1830cadcf035417c89c0a8eb1c3436348a3881e4aea1b0c36506c2228c1565405807e51d4a02435f886e0d7ab72c88710e15b8e17c834685fb075442b84730d02270406a830b0c3653a40cd8127085a028617e80a0924b4c1c698490188aa1d94334892e86bf233c46a89251202102c1af82acadc3116440d93a51bd522264448c98adbf0b3c37482ec88130b440208e1685db00ec12642e985da102417456dd905e061ca1a873b0c255b6e37182d2adb34c2431d9354adaf203c42949178092509a469c8d3122e0db2b6ac6dd10a55b4e19f8463091d35166a28d3d07ca35aa6a2c3db07be3512b68c4630676123ab67c00d002a021ab66c80f0d8d5b2e1ed91bead930104a6d4809803a003c0664805808200fc1c5469d90121a744025391ad824e4406756c78e721632b62c00902b95b0e1c7804507195b060098009019d5afe00f801101955af60ec842cad7700dca3d56b98cb6159431d85f0ad6f111460556a5ad4a00ec1c54c0b82925434af343e187c235ac1f18c0aac6358c418656b584ea404ab59c29d017e52bab58c4dd268719dc9a15309896e4c22b30c7252cc15abe0378306ad5b0a74af456ab846e08d418256a98a5e4ecab53c67910e95a961c5969304955a8e3748758ad43206c434569f86a220444068e58a80f216ca03569d8efa1e04363569bacaa4f1ab4cc18d03120092b4bc0ef06f6533c03783029d3b216474e5655807e01041c854cfacaa0c22993c65b264d0a8631685311d49028605082a09fa7533c7e980f301fe424278dc65f088a3c6a96bc5cb0c891d2633f92d70e915a5605887430c9e558275bce1b088a074c32f90fb12c61d8475b8e46aaff16242c3852f2afd56c6334881b1bd617040b695b0a5634ac46f5550dad2654341c555d588da5752b49c38b0dda0e3ab48c46b07991d2e33f874aad1f11140a983910082079ab46c07103355a2e4ab89670a8218942ec4e6d86a239b2b44c87719310e7e22e8907073d5a1e0348194acc7119cb315685852a0ab2b41c70f26355a0640b8862acff221cafa567d8e5e214ab3dc45d0eca0baab3cc465257559de32d855cacdf1194b37567590222034725567388aa11746c156718cfe4b12b37c0d7137959b623292e4acd70a048d54fb18b663ec2b34d0031fe20a048055667911e0d12b32c63d0c5e17aab31c8891e79598638c884aaac3166c191845d0eca5582b2fd3b500124e4ab2ec331066a366a76dc41b046e3b6c4395385806e4e12b18d4390b19564e0be949ca2d358c48b49593203d58c6b18827705064542b2cd22f2b3a46cab2bc06100ca0c0ab2ac78128020c0ab29c1832b75593e210837905a1592e198831b1a39590eaa7848ea9ef01e4a7b5633a04e46cc1349170ac633fcc1359000ac4b133c39e8043059d4d96221824126c9586e2328490a3e31c543c2502384ba5674742870f204647c41459222abc318d4aefc0bd014956b6142828904de46ea802c26d200956a64099324ab470edca4e55a189be161aacac5c9104220347735585ab7255ce76986c6aad3035441e8e7aaa9b18bc723503f89e240faaa3c5810c2554061a883caa9ef0c6c1299000a9df19fca7445078a0e0b3aa74c61b00d24aeaa73c44302a6030c0f350d5810e260c01c81e6a0c34ad46f541fd83aa07f40fc4fd39fa6418408590d4a9bf3c446fa82871c0d5376314862d0b193c466f88f1105163c8aa67cfd31f8603e480d50d39e223b741398df0a18f00fc16950bba1a642ec1cc90c6a993137433b8582a96b00dc0445313a626404a6c6c4431d260afc1c08d8ca967271c6f554ad80c25234043549b80c2022ca46c00b01e151c69f59470917b) (ReplayFast.packedGroup 6 0x4d9c07780e7067a3e246059748a6cf11141a1936726a64e82b95c5b30fba128c0368f17111e1f5c1fe88430a4a4d9ca35c0ef2e914d9e222834326a61cf4267946b0d66039477b874b07253c5e29288bd888a054c35ec04303cd15662bf857b0b661a0c2ac88bd111e1cbc1fe85250fce1b9c3a080270d7a133c78b824b2c5e03bc39d915a9f875cac9b3810f02323f0aad6d167235209a480e502fab5a40bc1388287200540bead6900b04da40bab22c277234d22f6447964486a70d4c45e56458ab2388a35ec4dd0b66003439785252c8a1b9c3309781082e110c35e8644af03003439796450cc222f402480472f02210c1c95781801a591402380490cc20e2c45ec42506aa22f2bbfc14907fa072abbcc4451f120e3c1c682331ded1566bbc84450b661cbc3f385251cde1b9c267855903d95df6bbe900904ca3fdabbec27b04de4562bbdc65f0ab95de678d8153088a16cc39787e70a4a3a2c0f3426384c61832bbbc4cb001e1b1a0e6c6b303995dd6374951ca9a30d4ca6848e78d56239abb9c03d09955dbe991976eaeb70e04bad57718c962f02bb7c5eb071217a2bb6c00b001203c259ecb3d174a087c6344b3d8452088459e576b8cfa39ec239944d0c353a5e2218e968c9b19343248c88aed3490c816827723715d9e935927d09f24112aaac4432aa95d9637384c69d171b9c74546bd8ebe1af42e7576380720e4a5b9cb73000d5d86033975f8076022a73fc03b1ec90df61be8e7eacd351ac2218342a2ef070c1c081c8a2b7456cbaf917704d60a0cb34575fa2b60a2c13a9668a2ef3fd413b9152a2b7456c8bb826704fe59a28bbd1bb04d240ba8add17722b609cc7fc575d829a04f41db539ba7365d74135828320115d767fb827722b14e6e8c6904d04d24742711c6831c46125c59d821b16493a662218043008e3a628d5c4cd0ac140069cd91a323560a2c800539ba736407c13a9014a73709dc13991eca3374e6c16982d1007e466a848d0910a7a47eab17d62d2c5e088410a8b30988302bc620574196c65d02badd323070617ba763d2df1d8e10b2ba0d74119b20c9c5bc4b6386622d8abacc7550b5e4d4ababce9d2b095d56bab83312ea95d5e5a6831916a55d5618d8ca2aea7083c5085751a3d646e416f9246874b11541d2574b8c9619246de57498d062f8cba59748ae9f07bc012974d8c5604aaba5c20f044e2d4aba4cb1b042a2c92ba3c63b0b192d8e18c832516c55d0e86e902d01e64272743c0131d0d5d0618d831116cd28561128a14ad9b00540048162ad3b19ac0b881f49017202cb66510f8b1219142e2969c91fb570c47e8e30a13f427c0ee910eae7b07544858200adab4c340e556a1847a0ca48b84245848a23cab43c2fd17955976372961dac3a1d5a44fc34d113d0bf60ba82fd17e63672a46c18304ae0f42a06d3d92a5a079a0bac17507fe0bf4ba14e258cba3892487c65d03d905d6487817527a31104a0653cfae1a4f4436350c780c252340444edb80d2065a6a2c06f26352fce1088cd0921718742164301aa7a5a1a17ec90f10ae05d43408b0708e6186c4e081d305fa0c0422281492bce0ff496f809b1ed20ea601b81ca860305d44878cf701aa11cc4e086810ec60c04479861b26ee059c06b8817260a3604b2e8f911a620ba4485891d1a8a0ea217ec90f08e60c2c9bb885702ea1a0418088f32cba2c1c30d94e903a61feca0d812702422fcc22282fd085a079c76d82bb10220e4a5f9c3e10802405488181af184528fe32e85ea86030c049e748738186051c0f347fb88e64ddc185819a8c3b0f0c3fd4301921e05d4220961b07f6091667b84412c3611cc340861b077a53a44e080d503a6215c3fd842d01424ff40f3830b265905d6487861d17e6125c6378a3f159a5a84b2e8cf7103e1a0496280d513820c0438884731f5a21cc12296d522d220fc3968175218e072ab6ac2452cb200dc16986e52da95cae9b38fc9021a406a602cc05021e04547e256a197e631bc9e7c90f2dce0d22602d09b020e40aa566ca3d043a2b2a51fca3f043a2b325f9c61d121e119c21f84912a96124c18783d707ea0ffc1fd9741180a2fcc34b834d08aa094c67b80d51382205c3b180d7279d59660de861aa8375b3ca0d55678076021aa9ec01b002a03c29e8c34f003e03c286fd0c9218209ac86f53a3a60a0d22484c2390042005c0cb83d48ff7049c175461da7460e9e648821d1b390bae3fd835a855b0d3421c81cf052a115417595151212242c30e88d112e224740f082ad06ca0e9a9d1c90f274602449d5d30506894e8e1ff93d0921f243c6ec534d88b2206cb5093a30749408e21c86512a79249609081f8921f243c4928dd71b3a0cdc1118211184633449838dd7269a34c43b283f706923e44b2c4925921e36741088cd1260e243c6eb8925269a34c43b28d9d0422334419b867f258a36047c8834920460f7c8df53a58dca205265dc65f028e5caa637cc6f043a084461a4c6f98de081465d4937926e37aa492d3ab121f375c492954b121e34c419193a507fe5d0a9d2d54b1a621d941eb846507ea36047c89567274a0ffc61155679b020d341fd8d5aa74b11749d28dd10cf6186c95d816701ae0e8cab382e8921f2494aa5843f1bae0244248830f089611942308cd11b0234c47c882050cda03643b28c91256e0ba49578dd1121e))))) (q (q (q (ReplayFast.packedGroup 6 0x228c15082ef0fb61f24447837120024c1c11a867f1d96388cb1d932b002a00240be95a285430dc445187c90fb616bc1779307088a19fc800873b05421632451c2ef06e251e433f88a31dc151e63f3877128f251aea3590009dc31cac42087c31dc23b2c1aa9572ac6b4aecad2c419081e0e32a35d59d2c6a4cf2a0ad3031a9a26ea7a3d4150b190bbe17783710cfe59e41fe8e2285df19fc0ea8371088a223c421946b0f961f841a18ecb284216242c3837b08de18b4320853105de01c418692df1dee10841c98f4703dd51ae1f88847111e19fc1b893072b4a5674ba0946aab4b5d04222942105421634a1c946a8037006c00680cea9bf0d549c74389aeb6466a1b8c88f07121f2c3e183712b4946ae11991aa86e3537c1c487cb0ed61dc43de83fd107a210c711974908860dc420d82d10466090c1c08e470c563b9c3638a1513ae089c4f54a15845228521b8d4e703a6110c1b882d105a655542148237028207943a44f1388860b4478982d4a337110c8cd54dfa9be0e243e587c32b4b3b0480054dfa9be554e44783fd2e91537e1c487cb0f86223c1f89788a70f45a41be8f231be24d9e13b8edc9e23537c78852c78c6e19042c14ae5887a4e1a1c4c38915ca223c70d92c71c4539e62228e78a2ef08cc11b8f0a900b03341209553100939b6bbe8f168ba71a0c2e94ae587fa0e2470d888f1c4515fe27f92568ab307547364389911e2b941c493672e910e2657285590afe0cf43f087dd0cfe05cc1c492c52be603948bb915a871315fc3f0867f02e603ac0728ae50ab20cf43ee888f1c46539cbbc8f89106a5c248ad8443057e0e22572c88f07fa5d242ac857f067a0fc41fe87e10fba223c5724d8d818e3a642b04ae58cfe05cc07580e52be6388ca73939b03aa36340fb95a48aff15fc57283fd111e4d9a572c57f07fa15640728ae50cfe4b1407795f320012b9633f83fd0fb621043e7817322ee2da22bfc88f2e92223c711855929ce593c2bf87db0faa03ac077974f106a2b94bab86b9267a4002babc0e501de4004b84c2352e115d3e42785a9200115fe07580e50cfe593c447855902e615fc3f3974f1c455c26af9846b2e115d3e22194e72ef23e24ba7838b1dee08d48ad574f816e0e261c481e68aff03ac0728725107621043e78b6904825de42bf564f911e5d2442383f101de03ac99594f3a9e651aaa6fd4df050a0a247a455a584660afcba754f3ac9e56921b8c44306e20e0472381e70c5e53ca817cef7255540068179000a5f3167c2c89782a2ef08cc1208f6922ed363e6c7925f09e649ca8d5c23705a13c6e6c790391d5713c48204d8f89f213fc92a48e78c9619246c74559911e239c2ac8f1b2ead1566473888f0ab215d43ed8eab2ead3c5e8f5901d04fe459a755c3fd01de4b14af991aa8ab3239c44785591e2e14a475587cf25f243ecb17569b8c922bd297cc52907fa19fc0778583258a4c0c8d5d74120013aae1fe87e71d561cac420962307225a6c0a691aa9e2f239c4478f1725f25d5e1fe936783960524b1752f9839a0ff4bc081caa1231ba43af4f178ab2239c1fe9757111e1f9c42096552bce42449b3974091cf223c78b88e69d5753d4bbd8eab0ac13c6e077834291cf223cba4855911ce16bc294888f0cfe03bc07581730b063c6c97c97410e76400297cc88f136e5654ab984451c453c6e47385290b5e19fc2c180ef111e211cba0873b0fce388c78d95e322d1239e44792f911ce1f843ed974901de5d04bc2d217203a0a2c8f548e7911e239cba45655acaa4e72473c55925f2223c33f80ef01ca03ac0b983432e825e143f388e7267a4002bc2c88f10825e14b479778a5f3223c1f8884725f21f84ba4978981de5d04af9946aa5f3223c97c9748af0f4e740f352f9908e0fc444785590cfe03bc07280eb02e60d0cba095f30fce4be40e684451dee079c05b9168ae9f111477b8f892e9d55ce392872b10821f3c7708239084255cab22c741004d53462e594d0a5f303447e197850fce2cf4b17978301de1644af992f92c8a406abc2c7cf268242460688fc3167a5e0c2c8909124215e0e59f8221174d5e0633f81732eb95d5e99184c7113a1bac1c8572bae560a14143904cae5740b41449242acd31b7c371838cac9f09bc14491d0ab4b4024138904ca8d7407490b827723514e8645e84c8a5b31b842664fc588b20eb6ad283ac8ab315647d84e9980923a6278bd46b0685174e34b85d30d061a5c58d821b1661174e2e98209163139c67e29015022240aa572c4432c9d22d6325864915c9190e7e490490a7a40da2bfc44301ca3e247b6838f02ba173496c45598ab24e8419e873b08865cac78b888f0fba1f5c26f806d0afe15ec25185b311061a0c29297572f025c34b3488b526b6190c121873d1ce23b4cac2862b101a3a747738e4f08e95e063ee80e51f125e048ad52d9a5b2057420d80212b095e067b68443111e08cc15a93292b0a20341c7813d1c455d5e19e8443111e16cc1fe83f1107a210cbc0970d2cd24d6c321847504865d5abc0c44303aa03947c4978107264b640ae81250836107c3228f0b0aae1982bc0c23304860ad499485cd2b095cae78b85590fba13742bf857b0b661a0c9d08443067a5db40ea97810a494e8678b888f0ab20d0c9b3c0ef2c5d3c5e2ac87dd00da128c2d98f172e56149444784450fae) (ReplayFast.packedGroup 6 0x20fc371872b0dba1c2c41b86ad02ea417419a92412b424934aa68d61248a47ac8ba878b047a491c9b98d0aab4355346b083db1b0e1184afe821f192d50167fb9057209e3c5c133878b2012414417a8784a4830894614505d8e5620ec0ba870b106e20fc357872d0dc61b74370848f00fa21e4926905d011e415a82ec83b0dc61cac0ba8879232e20ec41b883f0e5a1b8c37086dd0e161cac357848f00fa05d443c80910b42099caa6940524820d9c2df905d2b42478aa02c83b107e1cac0ba821f042631747a08caa891f2ee419a96252ab6123c67a8d51047a5a848b591630e860f9c1ed8da9182e35cca0288291b6221e46dc56259772589460b9577042e3d0463e5625ac4a33d421f928eac4b554c6a88bb9054608f41a284632bfa31f405696250aae41e410f957707b60bf4aae8d72ac4b0a8cb1287431b52501410f8db0a323463c8cb878b23215b168c5904504fe48f2b56d5531abd5a76279917eaceb51340e44c15982a01fc03c8bb6982b2cac03e8c1481b70d4406d564f8882243ab21c21f186d57c6b0d8091087e0d12a79c08f067610fc31195fb2776119ca79862d0cb257c2b1ac6330d191646b1a8bb70b222efab1ac59f0b32369ab14d6cd2859155e2ab88ca891f10f4ad2848eac4b07241e496251ff640c4133900cac4b589413f827322b958968bc8269237958567b2858ca51f586cabb4bb38b3a168c5d95241a3164a3c1b39240abe352643388345087e57ec20d846708ca0b5c3c2965f11621632ad6c06526795126a2489baab431c2c0329401105e30b437086dd0e5a5074a5e96bb29ba58a2ac2c0bb28f555ce8cb827f2499555600a96c4a80b195ca4c834529a25534aa0869108c6555431a95fd0aca155ca0288cb0395556e21f9642a9e71184a795555ab82555c4195553887a5694248554dab4a57d2a82c6552aa1534632a94d0a60302442339301275553ceaa08832a9bf20ec31154d18bd218cc34854a988c20fd424654798caa4ae2a35c3ff111e59f2a2ac00b00120214b6a543bac921d5c42d9454a8570d34b7754158b624d729c7c32d08fd4dae33f92c516714826983962ea3f3117c0fa42a18542161a459c8b309fe13e48fc51ff84ba4cac35595048493091c12480090d5650028f2c3f1287546d632e96148d33016c34c476183a61d8222bc4572d393d06220961a827f04fc7a051a58caa37da8cdc0e72d593e963be8fa4a2ef1154aad4bc9ad562f22497c459125d1e9e27787a6934701a44d150f980e257c21bec1d3070255341be4f89888a3bdc7c483929a2311646885029aefa56b268ac453089e113468a5005a07213ec8264ef3844e2812773c2152ea53b860c3942a9d970ff487c4e99827a534274ace95236a09bc8144e95850a4012747d017234a09cc8f24e8b8dd6133a71fc6650cce2d8207ec06f277d03de7e980fd01ee04147e44d8d8c6e19042c449258cee183a1c4c2611de505f608b81111f7905161c4817d039605240a2888f2c5d173631997468af301c427545578026002406544078e361b1a1c4c145111e5d221b8c04309950a8671f84ea82fb0514aa94159879218320abc28304d247320a2c1450f9605f43de87c90f8619fc1b884070542204c0ab933516d23b849eb92d3293e5dba0abc8130f96110c3de91ab0f9219fc41e815702b24f5c25185792cee1304725874b271d055e1c4975b02ad0a861b881450f961dc43bc87c328d60dc40be8145080e1f2c22187bd23561dac3b887c90f8619fc421883d0aae4f5ca4f85850fae3b9c25282a10d8d155e421837102fa051420387cb08861ef48d587c90cfe128c2ab8d8d2576527420d807105aa5bc4a54455789460dc40a283fd107a0fc4421817d080e1f2c22187bd23561f0c33f87d70542392c1aa95950b9a5a340fd44078f96110c3de91ab0ed61f243e1867f03aa3ec429284dd09c23a3c2bc96751d323a2c4278b690486392c647885906aa0e3c9e684070aae0b5420d892527153a2e3e584430f7a46acb3a883d07fa3a2c20384bd29be392a745ce990972392ca4e874b0b9a26fa203ce9908861cf48cd82d1080e5552459d1ff09e648223edce95115d05161b8817d028a1f6c3ee87e1067a161ca0a888f11665da4745904d04ea4022745c28b04e64742459c587282a19fc2c4862d07fa4e6c22182bf070207bc71147db916605f41b8867f0fb65cacbc242a190220a823edcecb08861f6c392872b107621043e78589235618ec773829a82af055caaa48b3908e0fc40be936b06e219fca79932b00de07ea3ebce9909910a8612186f085371b1c14d9584828b19fca108ecb088616ccad0872f1f62162429284dd09c218ec2978531028a1cf445987d70542210c1f88e991f120e4c99681fa91671f9ca3c88b2828b204c0a282ee91671d4c2218e8b0e7a133c8bb8047116551e63a98443108620f477395b9046608e411b9177072658940ab8808a03f363c755d0391d56413280cd01f202e13c480c4ee18cfe3b82451c6ab09d50bbe31d862d0bd905160a88145137e52720bec37102fa228c3de867f0faa162429794210b0e1f3c177875f10221ba442795a5289a07e2451c7bd0cfe1f542c4852f28421f3c3af86e70a4905f61b8867f114605f2770d44d03f5228eb3c930706850a8639e82a1101a2044363800f099d0a8633f963482fb)) (q (ReplayFast.packedGroup 6 0x49a427792828d6b20ec895927a8d5b099c8d9469d89da1ab434d883b0d3a465ca3d826723b51a767d48fab0d6a123c34e46ad89da036c26584cd0cb61c2c398869b10761ab447487d3263923a641d869b1143487c7d48fab04da09e48ed9447232d1ab69cf8e350d3b487c13691da8d3720fc41d924c896b0184044448f857e3822155c2bf1d5d05d629e8031132a25ea06dc74f02ea036c37086dd0dc61cb441f883b096a123c155869b2d8a16845d7469b8d3a5134661807f0392303a155c48f05560c3c25a874f02ea036c36e872b0dc620fc385883b27461ab4a02807d175d123e39580db05560d2c1a484b50d3605d437188370e1620ec2478d9d260a369443c919725423eac7d4826706ce476c6a4806529fd123ea6f84b505561a6c3a780db0dc21cac371872d106e20ec6c888a106920d2c2df829729a2123c6ca8d49095645fc1b39264914305d43a78593096a0aac34d830f0dba1b8c41d92408d37036c395834b01b61a6c6c8872b10760d2431192af2412367234dc74f02ea036c370872b0dc61cb441f8837107614cc924869b069216fc14b94d1091e36546a4917509560dac885958b2c511a6e2c9923c855712d40ba80db107e0aac34d91ea855712d40ba80db05561a6e19a8bae855712d406d86dd0dc61cb441f883722ce3c5c90c921b04ce0d9c8d48d4900ca2da44658cf10556424a25ac175107e20ec19988eb096a1a6c8f583df19d220a44508d0a8d3712d40ba8333107e47ac36e84b5106e1b8c41f8b6902ea0ccc41d83e507be34fc414869b114321ec90f44b590761cac0ba874f096a228434a9686896b20ec41f872d0dc61cac36e86e101b605d43a7834b096a23a41a48d35249a465c1338d73007251ec8ed4d738dc220dc41d92692542175c8904d3582ea1cac41d887b10fe5a1c69a958b1aa32f4410e8c96891f1cb404786dd0dc620fc41b83910886588c0a681b905ae022c24793849a6b20ec98248e9933e23a443d93a3289a1a6c661807f039230a234dc3e507be358434d8d86998715c481948e988f61a7691c923709e640b225ac83b106e20fc364872d0dc61cac37080db02ea23ac25a83492d0e534434e887b260a373a34ec6e10dc61b2434e423f806a08fa34ed19724d24a84926803506ce1a7225ac68310fe49342df83e50a66465c93492a1006a12d234ec69d11d208fa4cfd57320ad22862ce887f250512d625a88a10d3923ae0ba833301b61cac41d88eb133a487a475c83b107e1b7406d8175066611ec475924c933b0a8c1a548eb854649148f587a129c248f23a7c0db0e5a362c41d8837107e1cb4371817511d61d3c1f2899d1ae620a46dc474f907620dc41f872d0dc605d447583e50e9e21fc926474f87ca1d3c6dc899d90f649323a7cdb107ca209cae08db10caa55946d68137221a36c48ba8daf0ce60e5c3a7816702e2330c239861a91d71acc35888eb10f636e44148d731aa20f7c4138829072236bc4ce8c17027a05348ba874f02e23d5c661499d82da45d43a7d13f07921d3c8dc8269205923ae6a8924d06660f7c6b98817105e20a41a88daf11d636e47b6866907d2114c96d960c91d7305cb118c7d044236c4aae95768d370d447b64557a4f65134a1c914f0732476a247c83f106e1b8cad2872d0d5e1c2c41d86572b82550482e950110650bc643e8dda82eb20ec41b883f0e5a1cac36e86e101b636840ba86e30d920bc41f283df1abe36141c895a506a23db424781b920ba5402247cda11a120c941a58f1685e336840ba8db5246e45d4178902d09e659d491c42f1a48a492491b8da11b6a2f3c19891eb06960bc46e28595095648f46e694d10b7d0bc615180350a661a6c4ce899f11d60bc425a823f0ba2175c1ae910d255e58a20bacdb5184e01fc1f4808f2059036e39586e30e5a20fc41b8175179e36d403e848f011e309c81683e707c6357c06d8d84891f05d441b883b0e5620fc371848f0aae1184afe8c95179e087c6eb955d040a33522abcd8507b65ab2247c72b106e1b7441d872d02ea20fc37191752a9a357c11e8d09087e556c19d905d2aae34d48dc82531b0905d641d870b106e20fc39686e30e561b7437086af091e05d42ab9237249a42745e5887917a220a49828ba1170a5824726455782ea20ec3858837107e1ab439686e30e561b7483e8bcb2186155c8658bd110f2553495083671725432e4148ba107b655345c950c39796465c43c8bd1260a20a45c28ba12c12094c8ac507d82ea20ec3858837107e1abc39686e30e561b74370848f20fa45fc84ed4d1178a12ac3118bc0a0fb05d441d870b106e20fc356872d0dc61cac36e82670aae554c5c9905d06ce475a82ec3c92b0a07222abc27f04f2023c596940507c620a45d0417590761c2c41b883f0d5e1ab439686e30e561b74370848f066a01f42d08175213a155c04794051fee3c5c2a3882904ce402417a96088aaf0cd4a4c94d127764174aa9940529e60d1423195c70aae58a40e283c920fa430c2bb919104ce476c8e9878b23a9430e865826701ea430a865c0f5219541f683e8267210d4276816924523d6493491e94f30f160d1492384630aee571c86e855701ea4272819d03520621e2c819505d88ce5264afd843f275505d682e8174a483462c93f9283241a099c3c591cb297a4a0282ec72b107620fc98041759076) (q (ReplayFast.packedGroup 6 0x12be381881700aa134424d80810c6e18f47cb8f630c1a1b3c25786e90dda3e6c7d187890e6a1fc4391898d1316261c4a1823112ea3bd442793391d4512be367808110b6190442c86370c5e215c31e82330d8e12bc7cd84d9816e3dcc3ab8d751e3e14cc0188795138a12c2257c7890e6a274c5888af910324d8a02ac05509b212bc3a786e310b62164119872f0e521b1c78f863709a218f440b860d13c617dc751826f050a3bd4a018f4493c72be419a89f08e9f12bc02a84d90dc6216c42c82330e521b1c1a780111c2e1d3c41f8f45050a3c7a3a7cf330e9e50041f882851ea91d3e799826f1e1112be15587df1ee6015426c86e30102216c42c82330e521b1c1a780110496385c15f8b0f0e9e12bc4f189fd15da01e451083fd1652392471793ef04e6389a594c53d01e63dbc2bb8e5e93c7216c42b8fb91c8a4fbc2bb87851dfa39ac16d8707012a03cc781474f90ae2c5a26bc53d1ae912be3b287df10ae16c45508b07067621e444a8faa80ab136437184d10102190431b8ddd00aa12bc3ef82ab0b1a16fc20b841f10ae135c077957689af0d24afd8c1509ae1d945dd80791831135e5bd807917e112be3718ddd010210a420f84d70e9e4cfc1828d2700ee215c4f18db717760cd403c90d31dba30641fb84ae93c701dc3b28bb70636434c799884710be278a26bc72509ad278e786826f1e6d135e371808110b621641198ae30d8d015626c86e31bba3dbc0168055010208ccabb89e31e5e3dcc3ef8b8d1f721bcc369930709ae0d144a282bf25ee3e9472449e390b6216408989ed04de1b1c3878f0089b3380c37184d10c8218dc28c8ddd1cfe1632121c85b09b1020604089e31ae61c3c48b84ed29ea090c59494ed1c063d14821c2731de93776384950e85571574320862f1ee60aac2b2455d8c8218bc2af80b70ab92ca6317863d1bb90206594824301023d5c7bd4b298102090c70184f91eed278e12180811e2d1a5e34b85d313c62ca25add74917c62ca45d5820d16b53a9e24b8e2316522eac10c8b428487020401d82431c2e245c7538daf1ef53a9e12189170076385c82180651d4e41741818f66a0bb13c47cb4ea78102090c48b803b1c2e09343748247083e410c030863700c60804320862f057e159483e84f11f5e39a4753905d1c8141f66d78f6694d3266c991424389da090c04743039dd209c478a4243a08601941218303130309d477a4303810213b4317863d1b5e3d14a7a849514d1090e1218f972086018404084ed0c8218dc37189808487410c030863700c60194040864104860c0c384858c8607107c21483030c6e08047348f231d4e41f41fc81f32ea941f677c826d1e91090e20f84292086018403283030032216c42c82330d8e1b8c1218f2325ca5d02821c03b09da022a040c4ed010241f2778cfbb04661bbc2038c3d9df209bc791499b8c8218bc027848f0ac502060408fbb20863d9c11986ef080e3be427694f52646245c61e899b1f6930f61c187ac933718f4400944b07021eb61398f488103410c276850101021c8414582771ec6128c268885b0c8210ac31b862f0466012470486ef122e35cc99194f50546101c647835d0e2614cc2e88ef11dca3c247808c3d283e3c144cd87f10f59442e7b58f731e29020682184d109da3d8c48b94f510260202865cded04e237c2861cf1f213b09c477a5043a08613fc276907daec2380a82ec53d01ea4fc2821cf971f7708cc371903291c300b4470440790b6216425184069f2700c409c46cd89e2264a040c6cb0d9a3eec7c980811f0540ce42d8859094651d2813c041057e4e727b9c7d91ee5404e2518c8e9fff09d477e4fa58a7a12c2778cef11dd23bb40408efc9ee7216c16096a29eaf3e5c27c8e029e2f380c7bb84f31ec53abe7b184fb1f153936b178c6f16b62eac1038b429b7320ac3064daf9eee13c47b14dad83724e526b9c85b10b208cc25086ef0d8d34fe36786cd1ee534ee032975e9a6b1baca3c4cc3911e0fecb694b69979e1d0c5e049b58882079a1bbc3772a31000627785370da6135c00084b0932b1c243e1873092f70e049ec48eb8cae4f7a474c43f0682124a450c61b2aed1d3e3a7870b0e611cfe239967e8d3b119cb7245f38cea119430d45578a5226d2295c3832d910bbe03180390be50a7e27680db106e1c2c41d87310d3a0044004800f0aae011c01e88e928924cf4a0088a11c9e1f443e2829f0a561cfc177934091d320ec34d869d0aae00f441f80490c11228682b927b09ee4a0a35ad05703664482304d45b04e623aa2abc69d001e004406d870b09da1cc434d883f106e20ec35a8995007200ec4508c2d2892208441786091c960a6cabf86c70aae1f4c0478fa52eda37ec1a14557872217bc4748cc309da4a8489091970aae0d9c2eb8d3a914323a493d46b58d3a036c38584ed0e621a6c41d87df0d6a00ec8cb8279243d1ad606d870b09da1cc43ef883b0d6a2da234ec0db0e1613b4398883b0d3a25ec4ca87df11422da65b4927b2892476c137921e99874714136920296d3036c38587310fbe1a6c41d9043204e09b4a249012932b415c93484fd250525ee41d870b01b61a6c34e88a120ae3eac93d850904e6476a475c2671ffd228627687310d6a132c82b84f70b5e4a0a35ad05709e649a234ec0db0e161a6c41d869d0d6a23a49cf88a091d3) (ReplayFast.packedGroup 6 0x14e4001878700aa157404082c11f5e391473390270dda39ac2578bf0800701542ae84d10c8218dc4a58faf1c8a230460a40019aea1f6c02a855d0002252c0018faf00b63c8c3d28dc480b7252c7d786d301020bd477c8d27204e24f47204003800201542ae84d10102000c28d8da6800735d4000800305ea01542ae894b09a2190431b879d1dfa09dc7058c190b09000e02a855d0002252c6ba87db09a202044c88ec11482529c49d893f128624ac087805f0b4e1e7477e40019aea01542ae80f9000202dc1608e4114fa290470e40018f0e35d43ed805509a202041be87cb1b7a3ebc79180011cd23b0477c826f1832381a000c6d300b604142d387a712c2257c001899725ee250c45c800101be1a8418887469b7b35d41be87cb01f2305602a84d10c8218dc2c28a4180aa13447608a41008236f476e8289182a37b26dec04100aa134413b8271182a37c2520ce2b04e2389a1bec0f91aea01542ae84d10c8218dc3f68bbb148229f41be90271c4e09dc60c8de086fb10a420f8e531c3a09d415f8e5b27b20df40684a7d89a2190431b8a7c9483134432086371c82230602082bf273a161207cc7871aea1f6c02a84d10102190431b80f9177623047d78ef90da624f649e8b1091831f6c04088c081f31f6c3c380f91aea01542ae80810dd20b044608f23148239a47608ef894831f6c02a855d0c5e18f4137826d1c0e3d2424a84d91f6a17c474685d71b79230637c86cf148103e602d80f9118136de7348e5704e2394a6d6c6410c6e2eea69fc72f15b9067615f819d048e4b3c068494b90b65c3a3edc0550aba134442d894b1ece1b8c69f87db1ed534fe4a58f6700aa3d74268885b0c8218dc42b8d3f0f0e1e343d28f6f1e2a35ee384878505f2161269fcd3f1aeb134402a92c69a7f34fc3a0894b1ece1b8c02a8f5d0aba216c2148859082e08cc38486c70022092c6ba8e3305aa14ec3e38ae89aeb252c7b386e30466216442d87090d8e0044126824b1d823ba41a780550aba10a43178e671e2a09bc6fc9567259e3c4a69fc0551a4f13444c8c641276d252e02a8f5d0aba020437c8d271cbe2fc44a589911a7e3c54160945f1ed50b0642d86e905821d7a69fc081050e0a243d58f3b1bf2125469f87229a4f1c7c02a84d1183237e413b8ee91d824b1a60cc03b182b018405a4bf180b651725ddcec10b092ede38492c696f73e6c05b8d7496534dfc963419d857e0672588c0311f491f6e3ab87bb258d1d3e3978e9a859b1bb4a7e83832cca205202ac081059a01543a78f451f4e0a2c13a82871c063bd478f87191ee652f4a408f9b1f3e1f6c7324af98e3227c61398ef88f37084c59644af9a7e1be49b74055859a01542688f971f4e1be425788391f4618f431785e91ec63e5c3678081107a3eac4f88e8913264bdc4c687230f361ea47cd8f731e3d27c67cb808109b21ba47cd879b1b6a201429044af90723e8c7b18f97010227c42578af91d12380c1c0952d04ee0a2477a8f1f067a519a57ccf63010218bc31e803b092a17a47d184af1d1251441c081bf2e6112be3c386cf095d27c63c38f631f2e1b3c040862f0c7a148424a85e91f4620142578e88900b00ec381c381037e1b36b67816089af020439144af938a264a166c2cd0f0e1c0c02a80811f2e3d8c36784af1d464dbc4ba44af9ec60b343c380551f2e12bc3668e03005a1b3c040828909ae3c7c2588f730f9a4bdc7cd8f9f131a22ba26bc6410c6e18bc31e827705123bd478f93391ee61aac7cd8e6709ad12be16687870e06205c02a84d101023d8c7cb8f450d9e09d43918ef5131a262c97b894312ea3a8c03784af051634ec70144af810210a420b8637083e18bc2dc85bd0a42559c01d81b925563a244c98fa30dda536c1258851111e1f543f08e4d1e264aea166c2cd095e18dc20f808118ee15dc7cf42cd900a0b34257805509a23e5c7cf852113e22be477a88570b622254138848b1e3d2be642d94bd1e3e1e7c2d5970f1f3527c67a2828704ea3c7c17a8ef4900b12bc02a84d11f2e3e7c290803b100a3c7c36689e3850e3d12366c03b1ec61b3c38180810c5e18f424a85e91f461c8c4c6898b25ee250c36689751d123a8c1c08dac900b18dc26888170c7a183420f842505ea3bd413a8f4523123a8c1ea83a10bee35ea166c055059a3e5a3d6c7ad1df10b367d584af1f3e1c0c040857713e225144a592f71322278c40287a90e461b2c16648058aee27c44a292f713c6252c4c8870301022014391879b13a63caa4f1c08110b602dc3748f730eae278c29987a91c563e4c78a49f18102517402d8e64859b39ac7b5805b0d9e0b324f1c08110b61ba43ab85ab1b690bd642d885705ea47c24e9cf731f35261e7058f731be1201636786cb2215136602294ea895f134402a874f095e205c04088571f56217c3c88db70a42212424a8850895f1d3c40b876300aa1344257871d0d561c0c04086370c7a3d8c30686cf100a13647cd87890e4626344c592f7128625d4751806f07724cb4744899310863e8a26cc6cf0102216c32086370c5e18f426c48058e9e3d144028f73050e3c7a402c81700aa213c040874f1f3622bc4c58943282239944c692f71ec61b3c25786ab10b2105c317842529fa3a24b328033102a12c4299853d1c7a543404d82bf2556201240ccf4b0516382a3a7c0551f2d)))) (q (q (ReplayFast.packedGroup 6 0x3cac13b86e9080e3b72001c0931f76128c00080550b1e157442c8233051209bc7d78ef91296017c38d95b8800301542c7855d0002020411980310dc63eec7ac80b900063df429b92c710b6216438486c71a7e2ba2001c0011f763d6437180550b1e1574040885b10b2215c11980b71296000c71b87cf1f0214e47c38d3f0d8e1c2c3938a6b1f0902e600080311f7602e478c80550b1e15743c387a512963df205cc03100023eec6fe951f05463d6437180550b1e1574040885b0c8218dc42b82330582399c7be8e370da614dc588893f133202e43c3878d1af63e0205cc85b10b2507c7c087090f8e2ba4363403180aa000404080b91eb237f47bd80311efa14dc3ce81051c6e529c49f892b05f10416082803b00aa163c2ae862f033904160008f7b1e321e9c02a858f258e01542c78dac806300047ac86cf00aa163c2ae8081016e0b044a5805f1c6e3c643c382a3006214e4a53893f25ee22dc4c68ce31cc21e9c7608f810dea1c8a05cc0b9022204120bac2711bd904460888f9b094601542c7855d10b6216411986e90582101c36387130551044602a858f0aba08cc0888f6b0dd20b04203830282231bd402a879301021b3c391898d25ee529c32086370c5e18f45bd41058172128c02a858f0aba216c2148859083e08cc7d78f67016e1ba41608e41080e1b1c79185391df21c4c0888fb3060a0b7c5be40b9817204147cb8f6300aa019c2c781750e760aac1bed3ef059b0bcc6c642ab82ea0aac11984070dda3e8a155c23302ea101c376863d0c5e17a402a85370f3a163c2ae8f9f00760b342eb8e890e060aaa166c73b0ef236ea155c9e31e3d0aa678082711e5d05d602a85370f3a1b2c77a86fb04ea01540408175138a4d820bac0810066271404084ad0ba23d144028e88820b02e425180550102216c42c82331c0e383c6fc86cb0f3a1c4c29b86c70dda38440ba8de10552517c4c6898f136224ac3a286a7020a37b41388df1057e4f641ae8802820b01cc9f78ec11be2378c08285a68553381c37d86f71bda385403993ef28123c420bac5370f3a1b2ca53893f25ee26644c687230d421bec3a38ded055201cc9f78df08173015404081751c0e37e437a82ab1be20b346f080b9294d0b3602a87630b1e15748138d8c855701540ba8df90a6e1e343b187410b1e157418787e71b8905d602a878d0ec61d04251858f0aba020420b862f046600ec0338f970d960aac18787e7059a14dc0ba837f06fa38f21bfc30f0ec610a420f83090e7634ac1708db6859b0c3c033878d0ec6128c2148417083e18bc166837d06121cec1388ee886fb026c9c98087004a04ec95542cd861e1d04214841705aa38cc29d82a919f90aae7cb86f500aa1e3439a858f0aba020478f82ab115e262c4c789a112560b3472f90271c6614ec17cc10f0b4d0b363b382db05c61cec77442ab9f2e0aac02a40b9a5ee02e2155c5370d961e3439a8081115e1d144c640b9931a517a02ac0011f1602e402a82ab06fa3dea155c6e31f7637f428c8ddd0fb63e0202ac0b91f160154000808110b62164317863d04660be47ac8f7b09321b4c37182ab29da0b3474185f11f06264c2eb893b06fe2bd4363437f8de61c24385870f1f023e1477687350fe208c444c42ab80020dfc39480011e7e0154119885910b61b8c36380011eb20a141398f191dda0aaca0e8e671cc238dc29e80f313dd0dfe79f837f171a0a1478c437f9e7e1c3c1398eec85f33eec7cb80b980023ddc05c8f8b0ae23e7a05ccf8b0d4602e417c8e0305163d1205cc8c105f21bd402a87890e6a1b2c04084d7131a262c97b89a101720b341bf89431bf2384458889931bc224f46f2437f86fe1cea4a1c2cd25ee0154365808104ee3ba47828b111326389c73b893d857e25ea166c859059902e66f880b926cd135e02a86cb09ad230617c86f500aa1e24365800101023d6478c8dfd118227140408b111c6e0afc29593d91f060e044c98e8291830a2c79f42f980020be47bb47db80761d8c32086372c291a8e7c5809305f2090e1448e0282731c7c788409380023dda02ac0010102024c7ac8f7d0dd23dcc78c82431ef61a8c6fe803b049a0d7409c8f810f2a0a1c79f849507023e0c02a8e8282731a8c6fe9775054602dc71b803104863dec7b98f1901021efc4a58533027224fc45b8ce31cc23b043d3c2711dd91a8e1218f7b1ee612be1448f1884873dcc78c86e904861f442578dfd04de3bb42d5933e895f3c640408429083e00ec28c8e351bba3bb47c0830505be34943cb826d1f0e211c79f409384663eec0498faf0dd23dcc2038f231df209bc1bec2f91c0d024e4e98429083e024c1be8edd04ee0be44c3437d84e20a246f682f98a1e5d8205cc429083e024e98f873a80bf216c84840558d9e264c05c92f70d46024a000c00100aa3e2a02dc5d715e900063ed80550aba1344040885b0c82216431b8857046635d400086e30e120d3c363801129960934001805b0f0a161476082f901de017c7958efd04de09b47058f4b01f30ff4043405f8a6e2ba44f78a590f421e942d182111e6e2b9c4488ac680b710a420b87c705aa016c29b8d3e80b71f1c008862f1e56349c7608efd04de382c4c192cf2725000e42d89ae80031f6c00085370a72000c7d780b71c81000e0018d750fb6000429c8c14800735d43ed80010a6e) (q (ReplayFast.packedGroup 6 0x1b4e8b6915f04de3ff2367c5f722991b2e1a883ed071d1b2618d8aa08d4f0d441f6846107951a8e3518a1b042e27d2351c21f0436275a350c4652bb518e639787ec8be328e456e80b314e5169e2d189ee8b4b276c9e889fe8ac7289c9e88a668abb11b48f2452b826e444a289d3450d0d137e02d874f1581125632b85ad26b905ce20394150cb205cc24a89fc82e71afc2d8869502e61ae49cc44d78c721a42258c4b1020e044c84b44b1a04204347e644af81ea03ec7e644ad9fb2041c8324495948e0814531448f902a214a203c05b15c5047608e9206877719bc30743b588ca541a1d7c3f915c90e0e2318f5086ff0064008808a86fb0df410e820713bd0df64ed8211144d0d3e33a83038cb21a4217cc57724c50a8631492aa80b7004400c84ed011613b435c86b109461284150805b1b1e1cc43ef82f9069e09ec181434f85421284251805b1b1e13b435886b90e621f7c17c964d1e2e0064008943f069e13cc13791c6869f128413791c08607016c25184a12d3a460a17cc05b09461284155d1fd09e6481a02dc2ab05421afc35c86b10d860be43ef805a85f3128c2508eaa858319f434e42ab8942128c78d904d09da1ac435c873085532c3c43c8b168543128c25082a12072410427790448543128c25082a109ee13f492a42a18946128492b84f324d505ce3388172851313fc81f426d887a330a082ce951d1d016e008834f1c02380c80e82891fee041470b900900b609b4816405b894240e41c194ed20a617bc02d8fde8513128c820823b04f25df4816940107764ce482a8feb0c2617dc57f419da8ca4f3a0bac72f011504e601b8eb2823b48742fb913482230ed41d74105846a1b1c1a78011287d03fe8268ff704fa407205cc4412b89024e049811302023f5a049d0d701f64072040c8b32031017e2208df2809f17acacf85ec800728dc52e400180063e2c0008917009e1bbc02495a8809f000402786ef09b218bc31e85ed00924c92027c001009e015602486ef2649013e7a28001009e144c28a8d7300aa1c6402f828b0125017e0008d730e3227c470340558002013c289805e809f000448b8417084a0e3c0a88d73011e01540278081266a023c14580011ae61c64049c2751bd9020620b8425071e0544047804f1bea4cd438c82771dc901560008917082e10941c78151011e35cc7a28e030e1e410a027cf491c0e2be499a4003800235cc00187170b1e0412001c00300aa013c38f800100bf4cd448b400380aa000c00086ef0c5e18f424a805e80ab000c2c780010dde128442d88590c2a2ca42c780010e7a266c861804f8006000402785171f2d013e001811d0002245c02494f500aa163c3208637010205440274081882e1094409838e80ab0004a7a932300061bbc31e84950171013e9b8808c8007000c0008093022201540408fbb1de2013c7d74081800235cc7be8f7b009e1c3c78c826f1dd9015608880010126000c02a8f7d009e12ba02ac0ff0b1e0004040823300021bbc203871f00aa0446000809300061bbc1198e0b1bfa013c09c40ff81260004377823301fe04446fe81399f760672088c0ff012600040888ef11e320a1479f4111827203fe049800300021bbc119804f1efa3d2c7dd84071ffe3eba049c003000235cc049804f1c1603fc7a5881904e63ebc3878efc81ff00042c780819336020439e409389a2163c42d8001094221643778b291e3e00046b9809301fe09bc77a40ff89a2163c5db8e0680ab015448b40938e3e000448b80552195000e2c780011ae61bbc32086370466024c07f81110006381c6f8819d0b061c540ba419d9be2381c20381748007000470487410852105c07f82d50b1e000c08e80011ae6245c02484a10c8218dc212863d046616143c08061013603c404393292eba3da4095400380060476000850b2ec10446000858f022235ca07fc58f000235cc07f81119f762eda07fc58f0c6e18bc34780ff0002245c247858f13361cf473c8a691ae6105c31b841f084a02042919575266a20b44159567283601841008696820b1c4496340ff8002163c4cd873d122e1bbc250885b0c8210ac31b862f046602046479334812701dc3a0858f000235cc04981051de2044429180fe820b00042c7899b0e7a020453480931ae61bbc11981051f7604463848002820b01dc29184070f59024e03b87410b1e1c7c04980ff80021bbc320862f0c7a4c8ca7a8a690ac63c4429580b989b2512a049c71f00ee163c0008d7309be148a040c0010dde0124317863d14e9017e26c85ec80ab01dc214842b083e3c4414493868007163c963400180aa163c049805f0e7601cc1be82330126017c20386c900063eec0008055010202e47b38f23005a14dc25881170f4a047205cc2330126017c20386c92872000c7dd800100ee0154040879d0172238497b898d05123c441dd8f330dee1c8a05cc00105123c5202fc00101263eec02f8c3d04ee0a2476e405f8006024c7dd800100aa020402f8f671df200b43698537096224fc49580b904e63d2442b85a50b4e1a0c3c387a11f6e122c44a40b981263eec00080550b1e157407f810b1cd2409c720405f800200c613b8ef48007000403b80931f7601542c7852501263eec00080550b1e1574320800305823ebc13b8efd0e761c6c03993ef05e60a82001c00301263eec00082331e46) (ReplayFast.packedGroup 6 0x2562011c59d0a2638c2001cad713fa000c0b9894b160d0066191801188ba55c2001c173160e000c10f8a46800705cc5838003094e05cc5838563080e4abc2d380111c1a22d40e9843f08ca37ecac884a1061e0aa400c86290c5e4b1430d92bb02ce035c01195e72efe029c03b811b118625fc34340238d86158c0b98b070552101c18784a100b61d6c21f802306b610b41498aff162e1b2455083ad25850066203856302e62c1c1548dfb0942119402d80110eb6074c21f802300321b0c96792ef03fa0adc0b3817f06b610b457f8f9f162e2a841d6c45d0eca2adc555825310360d341d646b988c21c9a12fc3ed2661007e3328e308023101c02d86b90022118c19d82970d463aa2008c0230032004400f825e8ebf436cb96922e8eb7118c19d92e88e9f119447445638ac655f42034563880e0d044478407087e05cc583849308ca158a203c40702e6257c583472787da538a154c00305511ac698982690506477a2bac9a70103020413c827d04ca46ea040c08104ce59aa203c4a7080e1ac4b1d857525891ac60b98b070d621c9c4014703911e1cbc42846b1894e0ffc40286b90d8637ec4198465080e05cc58386b10e0621dc15495792bea1f7c425470382e62c1c253969b080e163c4028dfb09421a1c4be92b5162e2aec6f58afe89bf146404544a782e624ac58344a587f2588a251d6050121128633286631601101e252805b0942137c25184072d7e41ea203c4070e9e137c35886c30942129c32f91b5259e1c0a3a7c4df02e62c1c02d84a328ca158a35fc72f0fd5129626f86bf0d62129425088c68e47118c19f848c8be311044a444df880e1afc35885f10eb6137c4b0927e8df31d0c71c45f180b61afc358875f111e3afa26fc173160e1d3c2d3437f80023b1219cc4291285016e02d8173160d0a2613d826504fa402a05bd15322c609bc7fa4081a34609ac8f6405b92761d8c3ed80b7130e0ce402d82890452020402d84df12750a2633289ef051227ac32584530a26219a02dc93b0ef2257c37c887700b60ffc7a0892a80b722cc05b801f0022033437c887712760ce404084650cfe23a41bf805b0be242aa37cc6f9116619fc02d837f1472087c4f6437f88ca257c040893b0946128428d837f0a3a1f0cb2c80908df31d8c05b833912be261c33287a10e4659c437c47239276257c70680810d62128c00c86c3003e03c496992cf116e1c0e40a946a8df31a1c4be92b510ce1b2622e845915211a8e1f992e68a3f223c474437f9276128c25087c70a350ce605b89fd0b322bb2164c43d0e050a9e8b8919d04e24582144c9eb10fa27fa040c93b0b660202125c327047a41da040c93b15c61f343e284a300320044250808b0ef2020436489fc816f24ec2d7880312761f6c05b897b10ee22bc25284a111325dec3e084412dee02e4abc80190d724c6c25180110942021c144851f142e27b455994f7152d02de457893b094a128412588990cbe262cbbd855f0f7a1f0490a928904fa02dc8c5424b9276291c10f821b04961f243e688e12af2275a125c93b115e0064008824b0f860a9c276808b05110a9e49d824b0f961f0c4578a47131e086c110821f115e14cc3588011054e462c12688b311c259b44eb42a789420a9c92c827d23f50a9e49d878709461b6c70f893f25ee24444c682a704fa1c8c37c9204854f4a1490782a704f6099419c904712464732125c93b115e263cb1f86290942158435884a3094a092c3e392891776399c2ea91ce849722bc2519271148e128492e824b09da13cc1bf904a849722bc90a893b043e08844c7928d094249742b085330d061e1c35880111322462c125824d0d460b2445988e107f2586a4c8c2a704f6387c132904b127e473c488937b05b60ce24c7c93b0d6200443aa87bd0f7e1f043dd9215251209f4125918a931716bc49d48af894a12842c788af2ef6200e4018a46930f24ec3ed8b16915f22bc495497b962e21f456b48af9276200c52387bd0f8223cc4574961961e2a2c3a18aec92bf27f44a5c2251441238610f822113d5231e47088c692870004168493d800210a420b833b05a124ee0b98b070d7e1ae44028785260e24ae531821313f90e0e19d838291c31d64bbd48c78d7e1ac425096bf0eb215822d3c5a713ee166457448b780b655da459c8b313b6084c51348b3841222ca40cc441091920160b98b070007008c00c8003100a1a0423988b7110e206245bc8b715ad23060d990ee8b4f165c2d348b78006285411389d6900b000c2b1c563140e08944ef45638426083c4eb40038ac62014001837d13d6084c52b45638ac6221c45745638fb6158c457cad70b4b08a44fe456387fe0244b7395f086fb119c457400390ba1a0c1be8003110e0ffc2d285631167087c4ef45918b22165c5d9428989461284144962709e213e481b48af910e57f22d2c213041227ac1ff85a48fb7220c3ed428989461284929828924d9226625284a10f8a1eecbbd47db8cfa1f6a40cc7fb0c352016114821513bd1f6eb0884a30032129400f87da9007087c4fe47db8eea163464c80f08f5b11cc18547a78fbe456a3d0c64b15d91e068d0923104ca478a3b3c23d1fe11d1e000943e8e8b204c72e472782961c9a39ac72f01191c9e25084a7147d1c0e1f688c68def21142f746cb887a1b2a37ac4732c6d1bce1a8846d1afd))) (q (ReplayFast.packedGroup 6 0x16c49dd4ac1958240b40d88fde958306d40d7910c957b2af40d481af21dd2af67ef81a31fd52aee3588ab78ce2551254bc1b5035244fa283c43f001e08dc119801d0682141c8d54a91846a005c0108239032e5a440cd46b18d6227e2541c4172555299e32c94148d6312bc50e822315a5137e5488b12895f003c00b86b110ee1a5425785b1011512be55d8ab709be0ffc1fb8a670d6221dc4fc86c10d761acc00786c50466007454184af1bee469432b8a97102a1d5c06681c310920b4c0c083492dce20ca55dcab70d6221dc34a86bb0d6616c43984ab78d6221dcad944af94ea12bc52944df8d6257fc35888770d2a1acc00780170d8a195454b88150396137c4294a678d6221dcac546b1957616d45338abb0d761acc11a800f002e08cc2d8808b0e621ac48cb4a6795762adc4fc86bb0d66003c00b88910d16505404587311506290c11a82330d761acc398800f002e022c04b806b04722acc956834927fa0b6c569821114cd2a0e4fc823504660d2c5698a8322d12aee55b93a714852ade55b889113f208745694ab793f208744fc820514be2b4c6fb83ff29321a5435d86b30d8a18a454b8a3903964e7c4294ab38d821acc95784470eae46aa541c32b066e2a0a555c56f1e8d2a86338953a895f087451244ad895e12b254bc00f0042195432c8162952321ec58546bf8b7a1afa3d6c8850f5905f640d817c951719543464a2d93ce085c5164a7d96aa460a53bc3db07ca2ac253aca75040e08444ec4a75946608144f44a73958612ac55e4a6b830e50d2534c6710b621a32533ca5f08de2a72531c50b0c1929760078021047208cc1c6838b1026057252cc235047220bc1e64567801e00740658567019d05f61a6970a81ef3f4c07b817d1faa04248314a5796d22dc245bc3092d56238219cc00108520ce416787bd116d291e00980090199154e33b84dd0aa51d163a293231d9529060a89478947f0d441f7838e9473551440a49f188de52524f6c8850ce6209c4f695c10d2a18ac4f84a3788de27aa513c31326d9281e22086592a4a281c9554a218cfe286e95d94e9118d285e2e5818b0c21285633886130c2215c4315868c940f17cc4e98e1293ff137449249fd852e02f407395e893ef27042bb80d493eb0ff40e249f18ae218324f7c6731116119c43849ed8cf221b24f5c675292a000c30d49e38b621a524efc6592a811dfe32c95ea8ef71dfc3bd86c6873b0e741cc91b093b744dc1cd912c93af0214041802493a7026c01f8002938b4aec20781ec936320a46f347138e6e1c4c36347f58fea177440a44bb897603142af49af8b5a4f724d3c425082e00041c58814934719bca4249a1a91654ea40ec9750bee2072001c0032579017e001805e9337000ca2a499980065dda4cbc003205d26460019778931f000c7c4498d80063a5a14dc0030535262e001975c930f000cb6a498180063b1a4bdc0031ded25a6001910e9017000c405496180065a624afc0032b2525660018f689297000cb9049478006568a4a1c0032d3d24fe0018eb69277000cabf492b8006392a491c0031f591d2e001874a9223000c79643b780060eda470c0031ddd231e0018df2916f000c5e443c780060f1a45ac0031b5522ce00195b8915f000c72c476d80061db2450c0031c9d226600196409097000c986474d80061d32402c003261d200e00189a28fb7000c9c546c780061b1a012c00300491f2633c89468c2b00f4033850b09d6185445684ca8f8f0fc4998472798fa085c5dc469fa59a30245d2821718d116a601e84c885eb16a41e7932a80d701ac17a8f4500020a047624563800226042b18eba8acb3cd40474563850209ac77242f59f2e3eac2b187dd0e4e20ec035884105ea0dfc7a282671de90bd60008425082e0e342148641083e18bc38796bb27121a7c39882d7079e1b84177856505ea3e6c3e0cd5519ce1d0c6af47279c0601ac0008ec504fe3d12142c001050a37d413c8de8850b000413d82851d75169e420838c8ac701ac1bf8f1f04f23d1217ac00105ea3aec76883691ce50bd6748836706d639f2166c70f271101ae03585a71f2d090e5ee8b5d168a080c595406b80d6427403582cd05ea090a035c2cd00d61c9c76e87c11be20bd69a587c7011e0bd42b147c780ca4b823e0c28306fd1c9e135837e8ac718dc20f81bd114101ae1bf826b1f560b3441e837f0b4e01ac31b863d1dea1c9c7ab85631eed1c9e032808f037a4b8417ac7271b5d01ae31b841f114201ac9a582831bd901ae31b841f18ee228403582f314ed0b3617a82cd00621f0217ac2f50f820b340008ded04d637a217ac2f50c6e107c3e347c185ea169c31b841f0f82381c3e3d34b11411f062d382cd0bab000476482691df10bd62d38f97059a3bd400085d509ea0bd4757917d1eed1b0e75a826b1db90bd670185011f150b363618fab059a3c7c3e582f4859b1b0c78f92c7059a1cea364c27d0d911e8641e86108e4f18dc31e94730c2226ea364c2651df11b0e2d38f97000209f476245a7908e3eaa2d2c0011dba3ad41348df08ac726eca2c86108a7b049466784a7881e4aaa250c0491c12535ca1344078e160eb606d8730872b43b47ee81a31fcd0d6e006839485530aa41ad90ab0a6e42821adc53b0a7a495a154d27f216a14e49304173886256ba001c173160e1694001405b92d2) (q (ReplayFast.packedGroup 6 0x1b2200fc879003d2be632a8a6894d70fdc5354af5807245ca50bc67b142d1bce21f96d084bf118412f46db87e21bca11fc6db047d2bc633691f8936322144d842ed8dc60bb2576c0011d9d2ba60008de895cf000476b435f88760d7a54dd4e91dd51d260ea87489527115479048af88d222ba480c4371201265e7439390928711a44a1493b8cee24ea497c669125d1f5ebb287d6884711144cb429b92560a6a1a9c42306a52a3e237969694eb00047494a099c364e824f2d62d18dd27861fb96f88e9708e43a549d58b8627fa484c16713fd2026233888706150ce611c823512110b7e1ab81792781033606689e1046a08dc18782df0672103c21f84472b3229d23dec9e713d10ce63de83388f7f2794504820b044a293454c889311e51ef63de8a9c86730c3c404833915262794111822914122a3c54c4339861e202454d86d30cb212bc369830f23561d040138235001e08dc010823915ce27a44ea820d13ba11bc33a92d1060a0ce43df869295cf0c3c8d58741004e003c0108239278611bc33a92d106721a42369c6d313d24d3c5654a9b861e08dc54d919514fd2a6e1878809151f583c2574809a3561d5411b823310120b3a16fc0cd13c20c3c55982df14da2a6c19a89e485bf29d4b2382de94eb279c54940cd819a278216fca7513ce294a066c0cd06322b4a066c30f046608dc21f91ab059e2a3c3aa830f05b608d4007801d019a223c479970d05be1eec1324a8f861e2acc54742df861e0b7c87582dd23c12ab611b823910ae119c2164a8f8a0e27e41918b0a927b2b4c18c8a9c8f7b2ab449e82350eb6141c3de80b893c30c3c0038a8f13c12b8e4f38ad289bf137c5694adfaa36072a546c34d2e890a9e5468a0884cb08d41538265236609ac913426584ca09f48ef4add846a08cc05b826504f6400a55dcabb000d2b3656682292c55014e5538052955b118c19d8aba954f087c1098a249547199400c4a7794ee2a941ef8aa2952308d411990772102099c8464a8f86620c9c5384a8d949a05a454742b181620ac2543d35d030258e42b9861294ff29fc52989dd0452296a53fca7f042a084c4f44a7f959608444f94a7b837a1842537c3f72db929b619d84632a964b9c2468aba949708e411984430715242648483f7079928b6aa38e7a942b08d411c83f719351eb6337801700421eb443681951429266636086bb0d661b1432a95510d9216f44cc44d78c62135a4f3ca43043a27e24edc23507e22a441e847c184d637b23c0c88d0b751d7e554822913cd1d661b58aac8da71b4c5ed89f28da7089c50e46ad83aa1ab2364c66f0d190e7e42a82950eca0e7a361c87d16251ab642b847325bd121e11a82372b3103c654989e9046a005c00e8a5301e2036485d4007890e0fec0488007081e121c11c823307f60e3411a88410ae90e76356839d13b644ca1cec3a1073a468a356d1f5073a44da32dc235046645c435691f6890f001c2328a5f000e119c589800708c62a74243885503a2001c230844b155a2a1c44f8ab8890f271c33684af090e28741078b02890f55e4abd88771c622c2a16fc7630ebe0b8416f90d0800f001c20b8493090e001c246c8470339121e00384170919067611a8233033a1b0c791419d846a08cc84e86c91d91001e32d8add033a001c2439578800f08dc11c80070859158611a82330f010676543865b091a110421e819d0122223c0488233046a15d43a086bb0d66003c11c801d0e6220ec28b8519079a2ae436980cb0ac11b4e11987c1047a0f6c585832922c5196e32d87590da512c62588ff28eb3110421e87592af22ab4521813114391d6600780212af2056c543823504662ab411e90f721ea09bc7ed46d38926196e11a8237047208cc32d80990859196e2438441087a21dc11a8239046615d4257888710760f3432d81c902ce1b4c5368a2914de29fc546820907b60d3452596e11bf629ea369c23504662ab455c823d07b602da32dc00f0042056c5608a1c8c2b08d41198e6c84e309c47fc457b8da628b48d78269204906760ce89f8854f08d411982a68abf20ec1e644b184e645420e6d01504d2468a0cec02725be1104007801d019608d41198adf033a12c484b916b235a043c07a921121b207341359220839b003c28c8f64833b4b7c220800f003a032c36086b30eb207342af810f0b5e3f0c007801d01964e340e686c10d661d640ce912b0466462c11a857b234d0676119918b046a469c36086bb0d661b1432d86150339196e11a91a70466462c11b83050c2b1eec2bdc26b241d157e2d7823320ee4b7c220843d0d821aec3598235001e08dc01086c5271a3f0c5718305033a18542bd908f0abe196c0b1881520ce42642eb836b154d2b8e11a9081046641dc3dd826b21292b7e01392df087a1104257800f003a032c36086b3021a04645718759039a16bc56f87bb215a08d4138908495bf046411a810d210a08dc1828adf21612b8e0808119021a42bc8328577046a04348458237060a42e456fc2df1532087c5154ad7912623aa003c00f002e00740e980cb000d2aee11b8239087e46acb22842c945b09ec1329010895f003c01084af0d622aec0b08add15ae4f4c50e954915c62b7c5164ae395762bc256fc13515be01fc7ef4add801e005c0434ad7895e1ac456386bb0d6608d4007801704661cc4046939a958f) (ReplayFast.packedGroup 6 0x196c2ba80f1039a137c33785bb0e5e132c5218105016e03e41858a59081e277c24240f9895e28ac0a88a73159103c61af8235046615d432d808d0d761accb0b888913c61cc2046c08d01e228941fe84af0c2903c6010801701f215840cf835f046a08cc2ba865b073a1aec362884d10664c14356847b01e22ac2356c35f23d502362b080d306be08d4007801704661ab432d8575061602dc046872f0e0a2222185c7a706162ac2356c0d306be1aec3598235001e005c0108233144a1854382945122d21cc45d286ad2b351c16007802114d22be4356c65902b91856069835f046a005c11981cd111226cc41f91691c8651422b0c0f901a60d7c11a8017004208cc1cb83390c2a065c35684af039a46cc132865b2c6644e4422883f28a214442b0923309da482c38287f110391ab61af823504660fc44ed85752a0220dcad2461586720d7c11a823307ee196c2ba84df0e5e290c30a43858b7a1a5207cc35f01f2196c51e80d3001e008433a89d92a760d3c0ae430b87c6284207cc0f9144a4ffc26f95b5039903e6069835f002e00840dd87fb01f20fc425781cd243d03e6010801701a606ec3fd800f265a100433d8385144a137c0e685bb069e26640ae40d386be08d400b80210466289407c80d31112073419c86ad081e0c2c0cf819b19ee1d640de883f22d11d661af8235046615d441b839114ee458c3ac91028d5b0ce400b80210d5a585c0cf40d381f2005c01084af01a60ff41f88195069e2b8a069c4af01f228941af8235002e008411c82330aea0e2c1c88a4b081e111441b83cd13ce544c26f80d30b7619d4337819e81a70d7c007801d01a6283454840f992ea08cc11a835f22d215d40078017149a03e42574a4d944a07349ff8a7e92eb0d7c11a8233220a459c8d4913504d2099c80e91eb1486211427685170a22486c8fe920712ea20fc90e475984660e443ac8a4c873b0d7c11a883707a20e7455c4a4d86be08d48d7826723e5290e0078017011528961af921e9433209c73d49f388ba4b0a4eeca19144927665158ad280a7014c4f989dd0412276251ec1cd1932222219cc46d067128be1af8237046650c40034a29ac4228a48ee826920b128a6141826b201928665148a5b144a3b9c1068a18945712bcb0789e690630a54b3d4339906220a49bb83388b6f16dc581488991122c0a514cee71de528965298ee71595182630491bf22f609a481a4a1d84ce477a50ad251237e09ac8bd4a0d94e228cc0598ac2940b297c10a8b029403476c8cb826920ad2226569887f16151e9e1ef83e914191ac60e9844725bd07360e68b028b6f2c4c43c8b0a890b2974257435f8b6e1ac4447888913f20d7c0298485144a085c50284af0b6e1ac411a800f002e08cc1fc93d32776022c3d3448593f216dc358833f06be285455380530d8a1acc36086bb279e0d0411a82330416081406c8a01145212bc21e9523090a28bc12990be942b28ac1028a4c91131ac44fc85b706be297c109955f160512162db86b10d8a1acc360833f0d764f3c11e8889090a2bb41fd8aa8911308d40078017050209fc13390cd02ea3f42242c2350466432486f82530fbe4eec55a435f8d6211944fc867f0c360d7c10f8225148611940ea84411e824b7c31792ab037628721afc5b70d620d0436086bb0d661b141af8bbb15010d7e358846513f216dc33f861b03aa003c1af84412b9e3d0496f91890c5e4aac0dd83fb14322aa403c823d15d10d7e35885b711122c4c2db86b10682003c00e80cb13f20cfc242835f17762a62242c46503aa4b7c248862f27be28f410b83ff14310d7e1878485087a0d7c5dd8a3c86bf02b450a835f17762aa21afc29508ba2154119835f047a41e250ac64727be2c0a369cacb08a62b343698a7f0d8628542378a77156a58dc23f92b115ed1ac656e89f90d622b4a573c659272e1f841a74addab6a16de2db8b0a953b087452146b184522c0a2dbc5b713f22b4c11482231606279c50e960f0d6116de4fc85b716062a741a28213260e297a54ec5b716062f24589887913f210fc19d8a9d17b62b741098ae714bd2f264fc85b716062f240ea8aad0882087c5214bdb88ca2f261098a5e9777224435084ae8b6f27e42db8a43042e081450e8a5f08ca4c1c1a2843f2bf516de4fc86c10d761acc11a86c503a611045568b130b6e2a743c28765177611842328ab9279e297c12980d9219d2eee54e8aad16262bb456e45b78882196435d86b3046a003c00b8233003a0cec75285b701161cc4576915a8b6f16dc9dd4bb7912a1ab453f4ae789162b9a576c3fb095d2b9e11a800f03aa4b7c31b8f0d15ce186c13491891c312b7636086bb046a08cc42e87850eca2b7496f8f4d1dfe099c7664add95da3d3c1338f008d8711140a485672bcd07363618ad2816f08d411980b715ba07325d9c5c30cee139c6dc4ba58caa566a5bdc87d17a10566a1c815896ab5674b04886c96531fac39b87ec962f2234aa0405780ae0254a5f42a18542186a176c2ed2a3e1b8c1198c2d0e1a1444398959505352c3e01e8b0e962315cc1834b0f80ce142c04545c58b8a155a583c0db2dad264e0068009033525d64ba93fb13252c0643e8c0e92870fc44a14add861e2b7235fc88d0d7d269e42c89a68977197c25d46a1887a1a8257fc1d525a10f761ee942a850b0a1486946c98caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c2588a9f089611cc58a887b0eca4dd44318afd102e02dc50b82e08f7b1d6457085930932127429f85410e86029c9568a888f5b08744fd47598b621d623adc659088e4ab42b392aa8eb31d6c3ac8a6127ba29123acc9fb043a1d623d3c62b12491e1631589fe8ef71b4c4b685fa8eb316c43ac476d842e288a3afc65726291d6e4fd94150cb208145224759a7762b523aac65528291d3609681c28e9308444fd4739841a259c24c849f15e62b542ed8203025a552452247378cf6560239ac43d27051c4e1a883f12d260334a71470ba4a2416c13991de8e0b1524a30932e85cb1154129831b05c91b4e24e849f124d1b1e39785b90a491b163db89ad2bd91b0e6568b97042635aa360c06d136d1aee33a835f0c35153e2a797648d6710cc9c746b18cfe14a432f82330a7a107c20b861b00064aaa29ec1d30a7a1912356ce7b08da5a9c1ad46a58d4a40b413491748d4b099c1398ff682b7005c0ad8161017a243a34bc0451c2d196e22381ec8c2b0a5c18645bb88324b8a09ac6710b5a518a098c5bb02622f6409b8c10826304c409a8c788b77315c5fe81331a9d16de39b96c68b4f00dc030939300a652d22d2c70b01b64e7a2bdc6e50e720072003c0071441159e00389d28ac3001c4eb455f800e1c4a283c0070ef5137e0038a368963001c4f544af800e286a246c007140d000e003800280bf001c02f4487800e266a242c0072065108e003842287d7001c4c7429b800e0a6a1e3c00713150ede00389868743001c4bd439d800e25a21c1c00710150d9e003901286bf001c4b04339800e257a192c00712b10c2e003894a85c3001c4a342dd800e250a153c007127d0a16003893a84cb001c4954239800e248a11bc0070e9108d600389108467001c1db41fd800e23820e6c007118d067600383c682eb001c459415d800e22ba07cc0070ed9033600388a0816f001c44c4099800e212a048c0070e990236003880480a7001c45a4025800e200a010c00712ed007600386c6802f001c012400f974e2cfc1038b56800f08cc00b800f046a0d7c010801d000e014c043815c80a7001c07c802110ee0672003c01d004221dc1af8235046615d402987c3000e024418586ad019a02341948ace812300841af8235046615d402987c301221b0435d8239079a11a42368784800f00841af8235046615d402987c30d821aec003888714da1e12029c091003a0d7c11a800f046e005c11c8099060a0f3402986ad06162aec043828481330d7c11a82330aea0084420801d2b4a12bc04c80530d5a02dc185846b13b902de1af8235046615d401088412b4a12bc00e8007111e1194559869681330d7c11a82330aea008442095a5095e0074231846f13b902461af8235046615d441d802080a7008443b835f019a24f41518006803b008443b801d011a0d7c04880b723d60264207801d08ee0d7c11a8233012215d4010823900a502de04c801d0886073204cc35f046a08cc04885750042210400e8a2b03fa11dc00780170ebe2edc0ba835f046a08cc04c80b7050a15ec96f8a7706ce11a449e84b083fb0d7c11a8233012215d401082390b4d014e2af8a76803b0074569835f046a08cc04885750042001c21f8ab30f9e46aa00ec091003a0d7c569843f29325644029401d86be003c00e800714e2032c4f48a33064e02b4548409187fa02420e6c6c313cd024607c802110ee02440cec08d15a503e6010835f091a0732048c021108e02445528021108606741af8235046645a407c81bd03fa0dac41e83f722a244948b783a1156107f61af8235046645b48d7826b24490736010835f09022aea0cec02106be08d411981bf02b90246010835f046a08cc048815d908e45a2048c47701222a743de4091804206fc0de8847095e0244441835f033a0fdc41e847710ee005c53f875f086204140ae8567081e07f44fc82290da62c220aec1bf07ae008443b84470d624aac225862b0c5211fc53d8933256a2ae45898deb15f504160f381e9081e034e314861a812311dc010889527fe2812046c325019900861af808d2af2003c00b808706be0234003843f23561d040138aad01a602442db8755145e1b0435d86b3001e1b14010939311e64f3c231848681e3094c7f8402181e202341af8007087e46ac3a08027155a034c04885b72dee141c479835f000e141c1198235020a0e0c21f91ab00420b743df4021802e00840ca823502ba0a2413d87bb1fca403c17082a682bb08d411991231fe2044c0d481f3163502460468aed01210416352826f04f642fa048c35f01220232078c35f011a024404683ff06be08d40078017046603c4043916881f30d7c11a823321ee43f4135910681e3034c1af808d000e10fc8d58741004e2ab40788aed0b6d03c61af808d000e10fc8d58a2f0d821aec3598235001e008436287bb0fa21d6c07885a51576119428393cf07d6161ca3f941729862114ab1946c81e3003c00b873481a70d7c046800705460334512408d95a60234192847d01990236078808d01a6289430a8827067212bc1fe87ac81a703e406984df144903e607883fd144a12bc0e640d381e2034c1af8235002e08cc07c916904ca51449e981cc81f303c404680d306be08d40078017004208cc422872f28a258cc0e6866f0b7626640ae8659129903c604680d306be1acc11a800f0466) (ReplayFast.packedGroup 6 0x275e1148d9693a71abca4449a5909a101c429499ba77615dc2a349998cb221cc22380532556004c2a1498f82724e4a496c7390c6604ec4964873888e21ca4c5c3ff25cd261e3b289f292f71dec9784977ab220ffcb33961a92eb02f43158339064a04aa4b6c33f2af51c8e22083ff0e450ebe19d83ae92d7097435b86ab102a5982451c67f1976197c2ec949d11462712389c44303aa0d440bf846b2c763dc41e3871292d30a2cb5a496787fe221caf842bd856a0af421649658c523a824afc46512be201a4b0c46512bf256411c495d829207124acc147018626d24a5c3311b2d24f610e8c8c900f2f1c60f894b183e24f45e38217041632342468ccc8d532244aa544df900e2694354435990b20d6202dc65909bd015e02d80568d53016c354489b80b6226a4aac44711ad253e231843f052e506497346398b7a18e24a1c80d1022099245bc5b10a49033e09c80cf273a52aa363d4f9113a5242184c44511ad03e625b86c681d30cf414b844708de075471d8e9d26ca03e418488b701d2038c4a18f26929b07f4b59494b8446365a4a3c5312bbd250e3178422927f0d341d2493d927a3742153d4ef054d24f65e38225183d24ee9838d2c8fc7220c3f1492b91ee0a3a494c467110e576a491c8791ba5244648682e4921f46fc8ff917a8a07221c2814905abe64cac037948e8d731964ae0425fad66005a07ec6b901fa097a470c46f13e2186c0bb81fc91af1964a9292ab007e1aee23586bb01365252463d4e7259e579c0a4862b017a0c94069841902560ce2462c81f053522f61fe8f52916b224431148b3911a37da457c46f2615228e05f832491431cbc4db47e393661dd440f882502ea0a6c39587e291332214982488b91164c12444c1432611212e44895568ca31bac263405b80b6194410f89fa8d97204c36547379056208400e46d387ea4aa225dc67b03a616ac29485530c8a12ec2e582328bf7119433d85fb076907360f181550da6159c0e6806d0e6d20763bc866a840319ec05b8200901716ac7404805945a0eaa401c5c30aa614a4984856726a91dfe274877b817e031400b476f89d224923acc1eb081e58da3a6c6eb099e22f440a44e38136070c7c78037002d027e33d8e1b0b8619740e984e325724aac2f581e9101e103c20b84bf0fea186c04f80b689c719ec2e1814302aa1b4c05180b7002e138c39b46d38cf6170c32e81d303f64aec4e280b7083e515a358c29513e5176607286b080b7176432886d300b62bf456a8dfb0e9a2982369c651045227ea2fdc5670c35127ea738232893b028c349449b911e0d0447944998b96062c0a0944085631dbc3e4405b948a17643ac82b10932127c24d89fb15d62c142cc86630c961274096814b15e6176c02d8965014e02c44b58a890bf6111c0b38229042607b456a86d314c112761588b05093a26d43bf449d85622c1432586630b32126424f849b093a029c2a0895512d617ec0b3822904262b542fc8a608eb31764328875914c227ec3bd877f84522b523bdccbb0edb119411c47598ca21d3610989fa8e7311bc0fe81f88bb3176450f46d388ca034a349c08d284519ae44a82fc895f110423284ae8ca30ac458245d9856217645824647911e1a822fcc46501a6530a2ecc22513f5140e350824485631764281876d10960ac440185f914921964a9494c3014e04b4402805b8932127c24e805a8bf317643b6877f148917663a68afd0a06176458a866b1006194415885d10932127c24d89ef102e17e44b689670e72287c2ed960b026e2aba2ecca610a062c541588e131006126c2f981670cea19443ac8499093e151c4f787d1102e17fc4b689670bb615dc3b6884b100617443ac849909361a4c929865703ba53e485345038562200c24c849f10aa22243348647039e194440589650a061dec36985db0bb2059c40d812d026e20042f98a510d96293a281c75903e255dc32388890cd221544018651039e080c4058965129e076c42582b10932127c24d85030ef61b4c2ed807702ce05c440b812d103a0ffc0e046478eda188c323888910960ac424c849d15d62914a94848d014e29842a081d110162552323c76d0c8e55aa444c74d15f9212e15888910b1e1a5240ec2b11006280c50781370d72282a405c49f093a21543348928900b188c57746d3893e126c369480385622adc579477b90aa19a43bd405b8c9e150402d85da8e9b19bc3a686590d221db644882b185622b523a6c49505621d6424c849d100627ec3b68805146a2afc5628217040a16540578a1314aa15040c096372c7225544ae846f01ae241c46288d7152a1d34ada8ad08e9b0c8cb3d811b080a01dc3a681e0900b27ec5228217040a287c6fd8a608edb27ec1588805101229243b682051bf62992402ca3515b2085c1028a130dea2952401ca450ca62baa3b6c76d14911dee24f849b0ef51f464e085812ed51f3e33793f48f8702dca5c47bf80d619123dec47304710ac6158849515d51eb6265950489bf111c95680bd2556030c26f42b1ab6a0ac458646d38da653ea3a4c4c9098e002445142b18e920ac22a1c13b06710ac63d68a4505621ef43278af30eb22b842c9854315124c444fd8223143d150e24c87430a8602c44fd42b194c21eb4522895512ba4ad448287bf15121d0c9838a9f056227ea3dfc659088e4ab405e92ab0186)) (q (ReplayFast.packedGroup 6 0x9c603c8270891f192c60d4289a94a123a138d169051209c47f84ac58ad61912561c6a520112afe88d9045034a452225ec4bd0a412aee9da806914552ae6033860e956b0b3c26c82d50dd20b3a0c9c257032650d23fec63d0ffa10b24a3c641299201aa052c017100e029214cc299128d1cde39b82eb1ee12ace981883b0e1e35143094ab184a62a4a557cbaf10fe2f3a178caaf10fe0bc2557cda510f23682556cd671aca12ac6b147eb8fd61fa43928174955318ac7314aa786322e1a552c26509ce160a551c1812c720f1c4fa4a9f8482022a3ebc4c70dd61f5a54ec33719a91136229844d19652a662d18aa28baf44142eb91fc8b0714a42d78582952b12fc2904a91807a528221ac435168d2a2601d86f09503075c96b4a7f86923f0a17dc2fb17891476291851d0dc2133a0f7c447100e1f6c0a381ee8977197c25d4a7b85aa0b4c02287da94ef01a498b4a73863e0cdc5fa4a71978a2f042558bb894db2e84532c4dd1dc12986403865a94bb29747124a5f8c56536252ed59f1e6114b62e18924811b14b40464a5b907e184a4b4c9690e1529661c9883907152956000948294a7114c22e8d10948702f45214a518466172ca278924949f4cbc01c8520949b139c41586129497245ca6d85e8949320ec3094a4580020b5a521c0c3016d28f636f8730946f18b405243cb86ae0f2a51ac4e9268528ce26e8fb0945f1734492417b830a05ea403c0bd100d288e0c2860f00ce070a0fac67b08de4aec30d818b03f9038e0fa8a230412038c5a34a2d84a60e8a511ca2d01c7038c0fa82131277087c61c424584a65b2a0fac1f5048a24ec0718b5f048b038c50d81f583ea262c1228a23048a28b60718b5e848b07d44c58244945713a43094a25802e3e3441e851e944708545d7417b82f6005a510c0bd059d07d607181f5095f286c46f41f583ea12bcabe8a2110122842510c0e3095e07d4abe82131012287e66b887919a927765ae820f165524ee1078b2c83eb038c49d81f511bf2cb422dc20f16bd07d62578e0d12762f1449d8b85095e0ffc48480e312762024abe8b5f1c7e2564957845b179e287c46f89dd03ea164250fc9cd2bde2f420fac1f5017a147a484c17b027607120fac959136a196c09d862b0c5a147c14c80a501ae24240fa4a1b842608945f44a1389ba14824fcc7db085924ee109822501c62fa410992af01c6331c2578e0d0426038c66580e30426329c07184af101255f42cc821319aa335c00f8665127527764ad93568a3f005c2b09612895f038c1228baf042a2d7a24fc229197d091611480e3042632fa071c1d50cf658f428f8447255e091423782972576186c07180b70186539c0f3865b008a18bc16782d7085a0cf4a979518848b147c4ee846513f212bc43b88e9093e0914508cbd1141f21e45e744af895e140c5e84a0d859e0b4c36e9534895f19ec95784af2e9619945c28bc10936275c5e749f993ba11946fd851f044a27e443b88e9093e0914505cc29140f21e461349f9844a27744fc8dfb101230a24fcc22513ba27e428f449f893e0ed24fcc67b08ca186c0c583b51bf6126c33280d7088e309c5fb85a315461d94191874113e60a4c11980c3136a011416b49dd93f22774502cbaf1407089c59649fb888e197432d81cd255527e64ee93a8893f126424f49ef96f62eba4f4c31916e9277628f887313b1276e43996390302184c50b93e300da18ac00b809b0cb52766b1b84192c72060407283390a86581a4ebc01f0b2e144a28fd3070a3d257e332801f0b3a24ee9a293568a3f147c49d894b843e24f61148c7292772d1c28f8221175d147eb1e8dfb076a119406b880926a2147c49e821b165e2c8c58f893b165524f659a8b3916922d1449dc25312470c743b292bf003d222e336859b0031222600a800902c11b3601c86cc900f030c00b47e58b8e2222156cbc7100e0ab43f2893d1a020c54696832f12da374a3f2c2ad12962f1a359c30f2af510ee441882513661dd440f81750fc90e7e2378297088e21cc150873903fa0c94af092ba854305dc09d82a0855b0ab4ada8922855b248c49e8d01100e2f1c6e9839f191a1acc6cb82ad1baa27a449d843b039e27a43b2845d052a21542328e132aba035c6be9515069a355c21e95fa855b1acc6cb893d1a022f1c1cf8c8d1246201c156888b1a590ab605689dd13d2582c6ab89ef102e151c3b185f32aba059c1568d7c8d670e7c646821d178d0e7e6e98923127a34044038bc72c1e355c1cf95f7091a11046ea8ccd0d66257c69646b388be19b40e88855086e0a543b280d92a2a27cc1a688772a4635f21cfc93d1a02201c491960f1aae10dc6e98bc71b2e0844666955d1afa11341ec86b91baa21ec3598933260e0e7c6964923978e37444ed89d7100e248c6e88bc713b227ae23289e7911e57f2491cbc7100e24f46808dd11ba627ac6ea892313f2279c69649f98cca168c3b282951c7227cc3a180d91b7e333410f88a3191927ae6e88bc713b6201c1be89d693cf084c9838ccc93bb035c06c89c11999257e23195fa927b2f1c403895f127a277464689e713d3081466649e7887e1194afd49dfa82627224eec95f2ada24f66cb895f100e2f1c49e8211199924f64cc893c93af37444eb8bc692bf37445e3895f13b3084c666495f978e27646e8895f13b7087c64649d99ba2) (q (ReplayFast.packedGroup 6 0x46c13b87b2962f2cb45f4820517bd24be14a892e94e71374528d3af27c9289e32c8b168083303c0208c232b7e2c72020cc1b181e308c0208c27144e4c1c5fb8a27260e0c846968c1f1a5234fc58e876503aa19649569415018629cc0358a510cb2505460b8c07055a5ccc4e588a91a8b1c843db4d3f9a5a30a260fc67508d6525460f861a9a5b27049ff8c1f8eb62c765ef821d16592bf644280d48083308c5138c271836303c5f68c21165a08740588bdf008230a46948b1d06c74c1c5fb40418cb227047508445181e2bf44e093ff18024c1c6078bed08661d741a38bf71e4a3ca484b844f052a54442b3939d221201041b1916a963b166c58e46d58daa570a513cc0f17d2084459646d58daa289a5ecc67b17b11626360858897f3301c40d8c1e97df224c3a74b278cea55121f2c3df07ca2fe23a9c72b0ea61fb23f5c2650fd52c96209829d1d49186605887430c3223f258fce7506192c7600c86198c32558257ec32d066e2c72387c70f0e124ba2539c5930b362c9a190c32117de29cc58f432186420c8c5924acb9596108457e4a5194862944a5c4d2b900e4ab2694cc291967309c43d8c0e98ef1cac00e4b7b96f63642418c68108e64ffca7492f4844f20c40fccc7703f2089c1128aae98ef31dc0fc8227196608942818a109a4f10f4aab41f9844e21dc0fc8c992e92598c0fc4a2d869a28b267ec16d02d632b2507c3112d0907e61138cfd196631dc0fc8a0e9a4b05b440d92d483f3089c43b80f108821a84aab82ad03f208945d08bd102da198c40d8b93178a05f4688d2f325a907e622084650cba593c750899703f1340626892d299fb089c43b8c770e9e283e11289ee844f089c50746db86420c7c5e7455d90521b6c2ae87151cf52b360b68cb090df2b34b2847778642311a2f1c8830eee178c4374a0f844a283a5eac50317a92d460b6816b16a1283e5d78a0f041e2f542818b5e945b11545164cf9908e4e6a4eec29d13b9283e1138a0e8ab31f6c2ac438f8842104c1c74a0f941e33661128bae998722940b04a0f9986283a516c3e31459330e659822518ee330c63b864701e20ab41128cd907ba2e4a671c97d256a37ac5d04cc38cca192c6718687260e330a671c597179d330e4be92b519862e1266fc441295133665d08ccf88825742661c01f179d32ce10d8c9b844a2d1a647c60b1091281e5038d0a97cf1d0c6d040f181e24c1c2574bb398ee2fa21c1cbb307052f86255926097bb2d8443c8b5c940f21f467849dd88d24e0a498ccbf10fa335a481cc9710f23252078cbdd101203c22a2c7430b2e151448195c281e303c460d8831844a2f02078cb7501e22f7449889dd076a035c61480e3184e007c4e5890d10622fb24eec931185224c40788a070cca24c407880e317c231e43418be713b924c60788931141f08945e84931844a283c332822501c6295c5e785971c722dc22a2c64b12b624c42a24c798b2e1be25eac21b168d03c60788b7597ee08945c24b2197aa087c59040f197ba223c07184af2c7a1a8463c8c6f08822dd499d808f281a305c5f68c07180203c45964c7997ba223c25786a12c7a038c10d8225168e11045ba933b011e50345d08bb917262dc4129807f0ecd2f8658e821317c131de107822516bd31be5ef8c69843e2cb262bc743192930f63cd8be896eb4d1c5ba40f1847a01f40784b7589ba16cc7d8947116e9227e22e8855113d1c5638a8f0698431d0c5f64c198e8632825ddc0d72cf12dee43f8dc4956b111c55a40a58fb60292579c1d72e39169e2d393ec8a87051c2a14acd96f62eea39dc73b26751e963d28acc94ab111c5794387870e29524aec3f912b920c618b8830982b2234b3e473588c21cd22e2c8590b892a6643c8a9882fb11640be444d88a21132158c883056124a621e8928982301844c14aab8cee2aaa3fac6eb0fe905f60b6817c934319544d04c098ce234a239bc82f0e6d2ff60598b6697eb1fc426f4bc38e862f0a5f8c74319f12f765028bdb844e08a45964bd9816e186a513c433144d2816607822514092f26222815303cd2f0e18b87b4977f2efc5e1876516f92eee5dd8d1f065e33625ddc323062a33ba51bd2bb083628dc4e24bb7ab2a204400e4b7b866e38b41958cde96eb52b4b584b578b02286444a4b1b907a184a58ac83d2815098e981826312492c2622c8b08962729bc99d473b8e76519c1dc8612961b4cec33b873b28ce0ee430b4b0b807a133a584c45d16ed27e617589f884c74c0c1314b0590b65aa255acebd01922ad2581c17b13fd2bf6372839295f701a498c4af78dba5b6a1c4c73d07112bce61088068113170c5778aed01112bbe01e80390bd52bb603180672b0117b641a85ec95c34fac5238ae0881319dc30d818b04650b5620482d495d740748f5827323512b8e8f5921704ea46a23fec42d0ffa0bac3084ae1ae0206522ebc5d724352b0e31586291b71287628d8a150a451a963528ac304fe09cc8ac46a58d4a46e21d6c82b0759285601e8e8a92d3285450e827505024582385c70b12d240d413b91be95bb462c56e828104ce473256ed23f04d646da56cd23d04ce472a35ac6b52499287650e919c81bb1aac06e463f8c7e1ff256ac6af15a71adc3984ad1a9ca184a567d213159a4a143ca928a959b1e3c3cf9286914b075c4524acbaa6e0b4a564ca472969) (ReplayFast.packedGroup 6 0x18bc0a481d307f210f423083510be20af436b41f9994e085469041459aae3482012c2f50d4d007e0a2801f004a343c69081f9043e2e120fcc55f18a500965ba801f804a05140fc8713003e2e2c21f864d004a007c0fc8713028a2e2c0718bc7172a20c45c8870b063a27244e5891d121a119433f96710c364aec5c4816701ae206c558401f8e2607e40128145003e1d3c39f871c8e9f21dc3a787bd07fe5bd23a7c8770e9e352200fc71303f200940a2801f1a921cfe21f864d910e5ce200fc0251ac21c4c07181f9028a0094418873f055a198c1ff8829087e119433f876d29d24aec00580d71abe168c00c8765003e1d044678487076e0a4c73f803705ad007e00f89cd12b6198c3268686905307e43898145004a038c4b0873f9a96350c6cc88290e7d20c638981f9004a0514abe8d4890534abc98888e7255e35042cc86872ce225f48308d388e2700943898b928f7b351c43c8d4a8e7f087c62a471383f21cfc01287bd0e260ffc1a2857c8f7b07e439f8465004a279c389474b815e02b4670473f804a1c760a28d488e27087c62e455d9abe21e46b041f9804a05146a481f90cc21572385cb95003e2e42330c67f0882258c2ec96788c1315d48c390008afb119440c455d9642086c1128b36862f1824a95870a804b009418b873f062e00940a283a90af631ca1d4c3fd0292579c1d487bc88db0c746a24317804a24a4012868108e6215c0ea8e2313824ffca7484452e26039407883a103ce0c5c2ae94e70e96260415d883107d629644218cf6862f1a0418b899686a7089c607431787e220a42364241862e359a012c145004a0d4c2be8241043e2f42120c4652bea37ec156866310ee4b94187864707fa117410f8b2b0e2624143b6800b001a053478e8241106a072c2b080371caa1d04330876525d616745dc4661973e206c12991d88afb05140128353028a15ee10f8bae86a72c8c2af8c970abe1194afa8dfb07f210f40ea868316561c4c4828b2f0eda19fc005800d029a3c7412092bb1ea62034409883510820e2c0e589a70b9e1984b798353289e39542be871d0af52cbe32383f90eda053412080c71caa1d045a38a9919292cae3238465068a4b922afc3f9259e43ec0a495e7118e18a42af9678964731cc491c8c70292579c1fe892307521d2a491c3fd2d6d0a9e4be92b51bd635b2012c145004a0a9c60782a719b10da633d8368854f10f41fd82a717be22b44918465103210f433f96790c3653a407283a1136a409c36b92f4854f119411382a71935248e23282a6915b03c42fdc65f298617ec0f6402583b619fc6aa821f0436388c5978b2b08ca10f495d861b01ae0394491825304a22c8c1a883ed2662009424888352d85200e456806b0b56200c4ea4d5583b6191c71141f99aaa07e46004d678cca1d943a195e49ac71dc429485c504ca024426096769aaf21f469b4ce388d60d441f794448eef21fc613431386261dda4b7c037278d228640d8deb12de2b6a0a2c22917b605145c988c71ac50f7e18c83df08a505161148b9304522f6c1fe81451ac643ec0a495e7259e18a44508aa38abe4aea450c47317a105165ed822908ee1a0c42e866510fa355c55182ad1ac64b3c31492c519c605141a3886f112a1d7452b922c828b4b3c31492c52bce5dc41fe8d6512861a1cb6083fd0b1e51fc9d793ed11424c0c0a2870a9acb3884b47874a9ac708a41108b469aaf08a411090fb168d1dfe4518d548abf4fb40e543698b5e08cc1b4942127ae1d442af43698cbe19ec294823311761dfc2c2424fa2120d941b4916b049e48aa050c1d510ae11cc06a8cf7138202849ff4d4f82f25bb2308c1590c2134fe8cf848b22f104ae208812a9a5b0034004819e9a5340c40d791109217035441d8e7a814302844854d259a4a34a4140826723b934a68cc827522b93496927917904d646f2139cd2504e609d4145900c84e74774139905884ff34a4696827f05024162696d0310506493a694d17923320a2c7fd4d25a49e40c413b91bc9a2340148224c21808e132a60fd04f252209dc8e94c1b993a08f465447118e22007260bc06f03912fe63348d24963b0fdca22417d8cd205f440d816d1a212c5e0f990c094e70fdca0749379a66094c6c14907aab2272a100c5310401234e41e91ea8dab10cc36a440daa7e04dc46943a5869a21548bb840d10be24741d248db88d6511243ac3ef0be5100eba2840308a7114c49b4715869a0f64ba246c58e421b122f9c3512d6d11b6236933129c61c5443a454791b6115a09ec13d029a005a020cc2300823ae460d85470be6241c709848d260e2cb444895cb0d421a542d8857702be2f7c6138bf7183a300460b80af0eca04dc255907329f2445a483ce13133630a246ac5b114e517ce2f98b16919f0c8c4f947fb8eca0c8c36247b38cb2580a2f9c6592c06151e2a388932b9a306c2a388930be62cb460e8bdf162e02bc5f780d127a61a8460b815f1802165409b85b520d517ceaaf854798362adc61385470be6384c06b88910d4212341568669165a30745ef8c01015e408c46792b5260e2fdc22e87650f6621a461096b917f117ceab68b168a8f235424688910d42057c33a846529d217cc7098b2d183a30a45ef8c010b36151c3fd80af026e5c0c2bb906a91ab2c5cafb8c288f670c8c2cd88cf11aa241c46188a905d2)))) (q (q (ReplayFast.packedGroup 6 0x6043078f792c7215ccba0834324190c4e6fd82ac848b04fc05081d5100508de0a5865d27c217ac4078370827f091405083132c325b040f58411027e105c207814b0cba383498382370016010c01b83b70bde210cba08343243d0c4e4518245862e087c217831308ca0ffcabd888f067e586c00f8411163a2414632824518a510be4a5831796e20c4c24f842f0986119424f83ff2af6223c19f961b003e1044a228905062e073c5d08b2117090c5e2298b351672271c11e8317113e461c76a44c3972a11941ff957b111e0cfcb0d8b87082251145d189050489114e6f5936a885f2ebc110893c8627028434184c30626383444a842f0a8a1d7422982291b41114e1148cf10b464a343a184528a8b07ac207814b0b7e19fc11c84bf010a4aec2f781cb0ae6211454a445384523642217c31309862f445e78b710142295cb0c80a703d610bc706866311fa4c1cb38801f10de2de42298b768627151410f8c95192e130c2a29307003e19fc96283130e2610dc30c8c528627007c3318c43189e317c1978765052a0c4c4f98bbb18d5151633f84c30cc64c1c962801f0a8a073c21c8bd10e16165c5b78b8316422e7a2cbc7130b2e4c1c3a185988e172dac5df8b7d125e2e622a2cb49168a2ccc59f8c791669130e45184c30a8a59c447345998cc638e45c245458986198c49e84650cfe4c1cb3892bb1672319c61f8d851896035c197870a89874c1c00f8545072e028424f84c30442073c4ae821f175a2d9c4808b788a8b0e5c050849f260e24f4261c3ff0eda130c1a295f1120a210430444c3829e130c2f744e387b64d32189c43108a6088418942a78862114a050d307003e028415388a30a06138c74f8599045233c46c88da1086e02c42a2459984523482271c0a1054e140c98388a31d3e21bc1a3875d14ae4862153d30701420a9c2208976854f138c15382291b29138e5e282a78142259c54c9307054e0ab40508105ac7206044ec800d028e138c08242a7ace224b411482a70b4616646e289eb1b210a9e11486650c921a1c4be82a7256a11946f589e71a26144c6c2492dace22c245c28b71174222846f581671396527448680d70e9d0d86962817f07ee24b4314814706c207a2095ccbb025605dc4a68324825711bc39c861b02760a84319812a92cf259c54c80a1260e2f4400f8da51a6e342c6e3846513ce10dc05885451bb52a6645180a092cf08a45e8492da58a05fc4964883acc6259a229c3d908a50286050821f1106088454c9663175d2a665918bae9107028410f81cf089237ec5e39307003e1c4c5e88b852ce22c845d04449844215ea050ca991656598c24f844911060282595c93d16474c1c4b34a99927a59c42328c97260e19fc30d8167153114ce2998c649533007c6fd82ad1532319249ec93d168d2c8644f94b295330d341ed96e08be74c1c61c4533991a37ac64b449f8be614cc54c849f16bd2a661ae8ae4829b053404281ca92bb25745a482211761257610f822918e917ce1ae85f3095e4c1c4ae49df93be37aa4aec5f30a662eca2f9c35d15ca2c8487d8533198e328496786290c5605244da83f9087a0d745af85991252193466b8cd50cca30641978a990dae118c4ae85f3181632c40e589f5084211649f681592dd24baa590c35d15ca14cc4ad4ae5a60e007a389cc49043e2dc2299c713125214cc389c2150e2514ce1078213165a26040f8835d15ca14cc580c5f50be52b964c08149136a43ec109864d14ae029c3ae92cf0c5218ac1fd843d03e2118c572895d0be6302c251830f039627d421093ed02b20c343b18bd12bda271c4b88b71055e08ec1c888411a492ac60b888a094b305c459c4a3f9962335c6f58ccc92bb052422281d306a211a416e8a3e8be70ff40a489b521f65b0400d85f3033e257209ec38d000204f24e6c0432b3d04f61a89653139a04f24eec0692d5d27360ec89dc934f579c87d801b2d82067a4bcd24d232e0a041339299059a476a473c21f1741202e294880a9007200c156476186660ca45b344238cbe1d84211425f85e6095c12f48c1992e21f46394879960230a2418c4f724e51e7e82a8feb0bee410216ed40705b91e5601d97628f1f1e7c3c7879525211e7e94d879f25251e6e93385f722890a7614e94ae895f007c25745138cc6168c28993748eef1abc35588328df323047f5458b90ae19f42c546678eee303a325ccd510fe32fa299c241003e33341098bc6848320c436b801f0f36090432580e30426082429980f10c9a2d1a325c01f134e256a120c241042620245e782131422038c2998a570cce165c5b88e3917a10906071864b101225e41208bdd10f2087c61d424192f2165c120821f1c7e2d2c37c8b608c97038c29980f10c96579c47380a71012335466b8b5f183255824d3c0e30a66193407848e790ee0fe49e88a1e848330ac61d8c3708ba09023cdc8e70f36084c5e090fb1303084c1048b468f371e6c47348bb812222ea3cdc20f0f35239e00f898111cd257e50f8cd519ae257c6654981998e43ec4ad4979ac862d724adc93b16bd239e00f8bb29063007c414c71d0f9308543dec22916bd1d3e14a83112ba51cfe1f896f88563220c158471d997e1c4e1098bae8e171d9435846d7803e329c1098b848c9b10f41fe814913ce26d420c950c85630ff415889790f921da45db42f5a59e) (q (ReplayFast.packedGroup 6 0x7e400f833f2af107e60468caa836f084c0a2c08d172502e604688771efe007a046c1f9011a0bc404681f9142202e41128a0a817302340fc887714220ffc05c8f410426287a05cc08d03f2240c04681f9043e2842046c1f9011a02e44f7822510f102e604681f913de084c4989307011a07e44f78213126210ec05c80f981f204ec2a184b70026201a07cc8730472106422381e712ea4aaa05cc1f9011a05144f78229140e0c5405c85a301f20e940db44b78cfe051c09d8543046628da1d2c295086e0d741a1825307b608f41d28eb12a4e3b620dbc1f9011a27bc1148da4817307e404689ef042659c4498408d8876110443b81f9011a084c11281b72aae02e41ae8c0717ee2fa422a831b04a60f6c24d8905281a2fb421b8295047a3ab41d28c28836f0d7421d844110ee55f4a0689eb07fe548c0f5808d042602e4653896b1962094c1ed9153047a3282046c43b088221dc25b955701721a141ae8b2d170a2e84113820f07ce094c32f896316be4aac2578905025a0ab40b68a2d124223340db807f177202342dc9395225d12de21d844110ee02e40f5952307fe55f44f5835d10ee2e145d0896b16be094c1ed8ee304fa2dc221dc1f9087627bc10f88c0887710ecabe8713086e21dc0fc957b07fe0c3c19f84b70426087c6298c39052a1194b0d8411163a2414632845504a60f6c76f83a5192d12de0fc83ff086e21dc5c28b47052a073c1048b5f08ca586c2088b1d174211541ed83a517a10a866208cea849702b412540f99ada21f46c3408d8e5e16e407c84b70fca146c033877b26aa0234b6c41f98d0e07e442b835d10ee2abc1148213044a087c32586670dee1a0467b80d508e64ddc4e088a305425b8c5bd875d0e062f9c19392188543075422394e910e60a844fc46878d0e140c361843ba6a21c12173c81706ba301c5fb832308aa094c21d891f121a0b9c14982e901ae5cf2382cb4704362cb2361c68703f22c8a343c6870b220df450d46878b220df446f468380c6065a0fcd6631d3e5d24b0b81f910ee4c1443b89b3104a16bc40f87e306861a1a0fcc8771eb607e464c962e88770f6c49f41f9855a1a0cb4481f90f921b0a0fcc877260a07e2188d27d23160a0c8224215a7b254b40f441f987b60d7443b81f9042a0c4433e877516aa5d42188c25306864c444b591b8842b07e412983db069a21dc10a867d13662d5441f843b2e8246a210ac87706864c4422388730cfa3cf44d988250fc62d542258817103e20fc41c87d90b660a6cabb84c90de20afc0f381bf0e9e094c3858171042a1c14188474fa3a2470427f90088e172d341148ca286ef111c0e982bf057a09340f386af06ed103621b823d081909f621b827c8e0b569c56d470399e221fc68446f798e621fc64a46d7a152077488c440d869a0f6c206416b82d62b32343c0910fd21fb43b48c768cc7312411e8c5c8c9318a40f6462185122b4c40a45fb84a615322d1ca531a4611546b7459f88620c64adb459d8e8a1f5a2ccc17b0a7d165e2e58b0289c70d34271454d9036277a2a2c5af1ac50c863c383208847386c21144c388aa1d3a257c44111590af600082bc893f11042fd448f891e0102217c6d71a190dc61ae84ae844f0684113428d8a9a1c12122ca4f02c1008e26180231c1a165a025c5612582005a011c0230096084c5b8404b848a008e14682130046012c665428d978a008e14680230986127c1ff870328d6223c39782890dda165c220837d0172548c3bb8b1312d10a362cb8023051a0dc410984c307fe110424f842f178e2424194875d14ae503411e917907b629b2217c4c306fa012c24f82df0be20d14220940d047a10bc3ae8a57231d10be22095570be2197c65d92f1255602fc09d80a10ac2097c41d939a86e3127c2cc428d8b2e0a34011432999764bc405f851e851b012c2618b5f19aa168c220849f281a10bc8c585ab19aa1d746638743231d008e261849f0b2e110401189e7111e1184a06828c85bf2d7c5e88ab117410a361ff85448047165c324804b093e55dc31080230426167c261837d08820ffc025849f0d060dc466b8665281a10bc343917512fe0f6c47b88a9051a32c2011c6490096130c1be8e3f2aee2d7c24f862108820ffc3418bd1179e16740118687170a25f495a940d1bde08f440b918b22ea16fc1ed8cbb25e202fc0508ba0851b3354220940d085e0ca4390807d23160a343db85bf04a21d8c65d92f1017e0b7c00b8235030616ecadd4621995616661098b928b2f012c2c8c98112b515164bc899e8a7f0ffc0e440238cca008cabb44c38986012c38e43119752084c65b427d852a0c4418b427b84fa09ec82344c3842a012c3de448787b232c211bc14b0b8608dca1144538c4214fa217c23d19550dc64af8ca6862f0d341ed958e862706143b742458096328209fc44f194d04e60b181d728c102861fb948d08d2353c00b404b80964c1c441813e809704fc74f8a99027e11cc05082450b1e1644025814b1382586411c93ed008604e437b81ca80972a6406880a1048a164424f813f08e6270407580e5013208e4042804a849f093c8f74245814204fc54c9307068e21bc122404b897e17bca85804a848b1a0c9068473047227042df85772ad2121a09fc13f06260914050813f055a1d640c089d5062e4be459e4317814204fc15685c30cf6) (ReplayFast.packedGroup 6 0x33e0e8811b03f2231c1d48007259e18a470d95e721f60ff405c8d81179637046828dc91bb219ac2198d65101a1d344a183df08f6084c6d8872f0b66033a109c4ab246d07e600380191ab5074600c81d103820bd443a41d1ace2046e0038cd1023602e20e0c0071ab504fe0038bf2823708445e540e3a972186c00fc40f1d41006600f801901c6557424686591bee1ae445989991a26348443b8d3710de0a9a071c0071a620066071801f0236557424686591bee1ae4459887727ba163c00c899911460c7c09f8669054e36146748bf11af104fe6ed8d0b1b0e371c05883d9027d00666d28da10cd200640e088a31b2107065f380f919e104fe3a186d48237001c071801f023604fc18f8dd901f2341422784772ce236041d282a6827f001c071801f0236228c6e08e9f000e3bec6c083d927fe059c18f844f08620bf46eb88770b3611fc4998935123222a449c88171cf61d8c5e180f91a09046e003811b1b3a3764706846513d63724afe8dd710ee03e468296951146370208dc00706fa3672071cb85003e035432c88b301c6035432c801f2aba37dc35c8ba10db621dc1538bd081c7007c06a848d175d03560038bca803f007cadf80d4803f001c071801e81ab007c06a8b850422329a06ac01f01aa070408d8669042233543b2887b027e219a08dc01f0236074435c8cd683a30704108801e8383007c08d8b5f179e1ae45e8876510f657b409fc9cf1156167a08dc00701c72fcc5e5401f800e038c08d801f2abe34c200fc01f01c6046caaf800708822f2c66880d903a255f4682888f2a46360444f85468237046c09f862301c6224409fc00702364abc00f86691796375c6688d311a0a0bf406c8765052a21dc467411b81c655b400380e31c1a007c33488551b822f2c6eb8cd11a62372432782fd0eca0c8c2cd81d108be03642e088772bda1fec97589c71396249c461890d0a6a046c13b82e881c7038c24a80b881c7038c00395bf1b39038e00f80b9197e2ebc6908d911b42036419180e3262258643ae83471e1e33c43a190d881c736843b280d91b2219646ca8a671b161b1c255935d05f2438205cc0071b39007e003801f06fa55b46ec408d800e5a1a00fc007003d008e00382fd1755007e6ce86b91b49001e00382291406001c1148221168e07043e48007800e007c10d8c68803f001c04680230172038c0ed801f0b2102e604680230172038e4c5800703b6482205cc007011a008c09f957d011a008c0fc821f01c62f1c05c8bcf17a22e143b284e3041f59c45d041f983b6164209fc57b000d03c61ed8a8c800f0234078813f044a07e40038c6f056231ca003c20f140a089461e8241055a1194220808d0cfe001c30d8c1d02ce22846678c06841f0234011957d03821c720fcc13f044a03c404681f918de31cc011898b044a31bc2c88dfb055a3254629801f0eca138cb388c6483f308940fc8a05187a309c1b18225187a090433082ad044a0234247851283f302340119311255e038cba582ad03f20b9c0e08213011a33542898ca683f3023401180e3055a4abc988974b1b421c7411385131a4104fe09f8b47175e083c16f81f916590b7e107808d12c2008a107c0b9011a2d7c1078b2d004638340718341178a0ab42f882de844f02341cf8022827f03c45a38baf027e2cb4113820f0cc22eca09fcbcf0cca023409f82e72ee22f044eb8b8481e303c410982250172325c61481c119ad0b9e046898b00450ac6abe8022854716bc33f81d528ca13a42c185af0cbe14a44a38a8109ce19143bd85c9117509066fd84ae83f3198411340f197a202e607880b9105103c657280b901e2112449e40f181e207e40e08bda84130cac19b8c9e83f31f24078c0b9011a07e433c80e301e2008c32f974908e64ffc4e094e91432062c3bd94c10412170c24e4209811a008c1ae932f0aee4d7a0fcc0b90cfa07e423981c1138253a407282090d260d4c06285d8841302e40fc8e9f13824ffc0e084730cfa074c42b83530cbe4abc294858b0bb214f454d85cf0ff2031435689d32e2107e605c871c8383023407c8022827f0234957802281e3023407880e300450356228813e8173572405c822501aa2f5405c40d58172089422d80b9817207040fc801f0d0210fc23388570412090444393770d3a03543b182e68483070459642098382598c61341f9987a0706ac480b8836f119c4439582817302e4281808d004631ba05cc8872cc6119c05c8441028b0d1424940b9811a008c2e9408d836e02e417880b9028a06dc046887703f2192a05cc0b9028a06dc0468ae5126102e60a281c101721ef20e0c0b9028a06dc65f4145842605140db8aae828b084c0a281b713dd051610981b7038205142f1837103e221dcb178149117a26cc41288c4838305140f881b710ee58bcba48149259e0ac41fe86292baa269c0e241b7836e070443b820904821a8450f4241838208241098a10841324a40dbc1b70382023443b855d195607e606a8783003d07060fc843b06e255f404681f90876007c1b8824110ee0704104808d03f210ec00f82a3127510ee21e88772b890a8e109820884db55f432641c187f210f40a495f52a46269c0e084192d4908260fc826d06e20824abe8b70841307e41368371054619345a3808d003e08245af41f9828a02340fc8225180107e60468877036e))) (q (ReplayFast.packedGroup 6 0x14c00c82ad03a63cc40f596191c4a12fc20b93490fe9090600c82ad020a04fa114cb05070508960038cd08443001c6ec421393562c7a0a5c14b1e62586471289cd1976070ca6080bf02f507e658b912683df001c68241738aa253e2095cd11025649f427e925e825714042bf410ba02a47a4085908c81e302743fe40a5800e306a03ac00719da0c9c5d5406d8c9e5a2a029c019055a006c3d98007003655f4b438019055a006c4c58a6f07fe2424abe8959255e111c0e9887700a6120c1bb806d00d616fc07892ef0c5618a403a8185157214fa03ac7db13f210b416b860d0fee345c427406d80320ab400d898b14de0ffc4848959144a004c05e80a525de4fa4317806c80a7006c00c82ad07fe55f44ac92af088e206420d80750b7e014c078c909017a201c0bd973f146901d61ff890912b2289403a80bd2b0e5092050c0071a6233446eb8dd91116370203ac959088e242440c851f08362882036c44703a6242428f801313f1014eac694248037111c00c82ad03a621cc00d8297073e01b4050866f0cb24d7402986b90d22163c0098015030a21dc4468a2500d61ff403a8a4d03de1d8c3be886b01e204ac19882111956121c469412b9b420cd46d08d8b197e1b146d240f18142014c00c82ad030a19bc32c869110e6006c4468013002a289403a81ef0ec6205c0e98447052e01b443b806b0ffa112c35c8baf17262f4443189cf115605cc5e740a1800e006c00c82ad0142209c06a866b067a0c2c43989fd01e220f441f970481e3001c00c82ad02f624240e48235002e019c06a881d145d028600c82ad003621cc03ac9fd1c5205ec515801680db21cc223882f030e028452f80bd03d9006e07c8019055a006c417882708ea01b41858821105621cc957844703d6074c14d80752a7a0bac07881852e7e07e4264821281e354f49ad822080eb0064156801b105e21cc223829902f604aca3380752556070c315876f1606022a03ac0f1037e01d2095c87300320ab414c817b003601b4410882b0536036c4178447038a072407880671d0a1dbc095862b0c7e07b415d857480db0064156801b104e111c0e9806d0cb2014c00a8737277a07be0c286770d2213a43b7883d0c765cfc2c6406d800e19ac06a401b90e60064156844703a6276c00d953d157601b432d81e726b618bc52f818703760894b0b847503dd089600c82ad13b6006c33b8abb0cb618ac3068a5f0ae6111c0f381b9255a29fc06a401b80320ab44398447053205ec30982b314be4aac274801a84434ed452289f8843f001c6d8421381b620f441c96fb057a1bc20fcc9ff09ba3ec49bc863e83df10b43fb884d109e385c78541e3800e34ba036c18500da184a095ca2f0f9a4d0a078c44703a6051c09d801b0c8227e2052c4470c56172c0f7863e8037051c09d80a48033006400d8149019e118c87d92cf075e0fe44da86291546006400d80cf075e2c02067c01b2c1e033a00dc0190256580400d80f1003207e498381e283f3006c5c941e3842232aa078cd49003704ac00c960102561964acd812b2b1604ac24a81e30256196400c801b108603c4592834b03f2052c0f596190bde103cb608043273a533a0fcc12b01e2084c43b81e30d7207e412f812b01e2299c36382b081e304ac43b81e30d72006402d821f01e211342fa8225045224cc95a8211147d087e095801900b6090200dc12b10ee078c00c85f5043e0884983801b0d8e09dc158825f844a097c1088209054d0ac63ae8d8b043636445f08d948037052cb0c96c1003509de00c812b260e090635c81f8803752440e2801b033d089e33a88e0843f04ac43b81e30d72006402d8053044e019403080f1089a087c1208763060e0c3c1538ba104bf084465842418cd2219c4e788ab045308940b9821119a9089e09592ad00a6006402d887703c61ae40e4806f01e2089c15f86a4844f11340b389dd0ec6087c33488671392273c48e88ab2dd605cc6c240f18256006402d887703c61ae46d28d6d01e232fa112cba10e2a2d7a110ca670255078e09581e32b15087e5e8821119ad086e6d08cf10e8636420fcccd71b4a08445e841e3825621dc1fb801914ce125403581f903c6052c98881cb2d82232a0f1c01902560fdc0fc84950cb24d743388a670bea086c0f141f9a92254948cd8147027607e20f1c12b0cb2006459283f708d217d40e9801b2d82232c0e5814703c64d241ac956e843719c4234865903a6111c14b805306b210b400a825701da173c56285ba83f307e400b4213a60e00620fcc4112ca504ae0038d5b0032033c23189e7000e033c00c844104365034109846306fa57f46c08dd910ee0d341ed81f92e8a04ac668421b8032262c0674213800e033c00c84410d46548c2f8833f281a0fcc1b08dd719a207e432f92f1197602fca6180a1027620ec4bd825f0096456c0c18db100c21c84a9c41f9800e341411e875d2e2a463a067c007003202e45e582112e510066067960f0032343c0e8c0cf2ada074406786b90cb2583c00c81f91bee22cc4cc8d6127b6339c43b8d5f0c321dfa0fcc1d1019e583c00c8cab042235220e8c0cf2c1e00645c940cf800e34c4003801903a2033c0fc855f1ab507e61be81f904da001c6688d81179637646eb80d92dfd07e60038b8f1a7a32a46ae80d908ae4adc46e8765121a3564abe84c319c9) (q (ReplayFast.packedGroup 6 0x4f640e086f70d0a37fc05685d3026e41bc834828b1f7d09ce06a833b04264f64aeb91872a5609cc17984ac8427035419f833b061e4c1c2468e670d561bb420882fd10ee08ec2318213096e140c10586ad029221d487d838f0dee5954b6084c32802166c18687630f6a26a495a95ed0f0610ca109c0a705fa21dc23182b1044a082c28f814910ea43ec1c786f72caa5b0434382af2802166c4b88212891b4c1c20895e725e211269dc804088230ed434243e78b16081424343b5840a08920fcd73f03f10e86a9183f30822236a1afc0bd02f627d218ac0190f660ab215dd541178d0ade32b95bc83670adc878914303663fb215bc2b72222069481842b7835a069c7f042718df244fa12dcd0b1bb61d0c6e342459832331a0cdcc4718ae32020c4c8870119017e02f848d01a9049e1918315096d017e093805f076a123407782b2824f017c1da84650cf6186c24682db01ca10240c68189024e011c022819b06820bf412d848b0d49066e232805f0cf6186c52183b50812063424f848d088223cc1698fc30faa15cc50685210b7d0626232805f076a10240c6848d031207ba0c6c039006e26d20c4c05f03120ed407282db031a017c232867b0c360ed4220825b281a40a20c6c05f0312063422083b508ca039416d867b0c36122c0cd41e79f9a043c824419b84b60d14a0687dd22b50636220805f093e0ed4750862b05b637ec020867b08ca53a4b1e848d1e822c3486a940d00f21b543b381c08313017c24f83b508ca10245e493ed0d4206241fd857c8313017c1da80e508ca19eca7483a11bf6127c020848b1581034e1c0821480bf0ab400c805f2e6e3a1c06981890882198433f89970336079a069c05f055a0064232844101a6264c06186490c35034e1568019255e0104983805f08ca123422080d3092221dc48297371d0e506c0c681670d461a741f1943d04a6153422481af1382000c87f418d8882049c090819b0e9a1922093c48d024e26d2069c46522521104232805f01a61234a218567024e03520c4c05f055a006423284411326258ca4789650c35034e0f680d30c5253a202fc46522520ab400c8189031a26fc1568019031206344bd8041091a017c4da880727da0fd466786f70eba34a40da81b11fc1017e232844107ea124444784410ace0914138848d031206344bd82ad003250cc02f804101aa30141f381c084e307b4317818d03122f242ac424580be159c0c682ad003206244bd8041091a091403b81b5180a0352122c48d055a06240c6897b0ace017c3ae86f70032091406a810f046600e47e6424588824354824405f8882017c66780ef068a52a202fc567031a0624232844100be23a43f087d514f5017e1568019031a50cc0e984410ace07b4317894f00be06244bd848d0b7e03941198573074201141fa8245266e1a92069c1e703da4cb4069419b88ca59e4001861a824f032405e846501862f641568019298617e4314835f29d2066c09382b70576126c0c48297055a00642be801500820bf4423932b2d9e09c2093c4650882074c3a796790c36049c001842d0c5e530a3a7c465088218a431b88a529851d3623294ef100d004633480108e6f4abc753471d8dee1d749084713808e133a385c7a5159e1e643d592a48e0b145c01e84cc8e071c6ca404007800e24da020c007008119ae003866a85fb001c17e46f7800e5c521f0c00707c11bc6003964a8db7001cb3946d5800e3e4234cc0070d311b1600392fe8d87001c5f246ad800e2faa351c00717391a760038b808d27001c66e4687800e3702342c00719211a060038baa8cfb001c5de4679800e2202333c00718c519960038d3c8cb7001c6bb464b800e35c230cc0071b0117c60038d828bc7001c66445d3800e37222dcc0071b95167e0038dd08457001c1154591800e30d22c5c007198915fe0038cae8af7001c654455f800e36222aec0071b35151e0038d528a87001c5ff453d800e357229ac0071849147e0038c228a27001c6094503800e3272261c00719f512de0038d02895f001c622449d800e324a247c00718f5121e0038c7e88ff001c62d445b800e2d0a22bc00718a111460038d1c889f001c669444b800e370a224c007179910ee0038d328867001c6834431800e36ca1ecc00717690ea611492b8874f31cc0578d90874b09ac8dc439f96c230ec10e8cc08707026cb79437d86e232fa1bbca4711950dc60038baf1b3a082c1028c0f18e60d8e32c92cf04350d86337875e814719d4a4a80a309610d4e3d487a30f2e497c93080e124c50cf626494f9007a3f22196c85910b6007218ec3e907c62e5a185c31d06322eb217cc5b129250bd6238951285e3103c9f942e780ce13aa16fc007074d0af60038c93043a367a159c0071a610ac60038dd68537001c669820519250a660038ca484ef1964723425f94e6143c770423780320ab41208a270436014c5e7832d092a299c5e08b690eba2ee411b86c704ee2f12120c0071796086e0f58495048107ae00c82ad048219bc32c935d043607ac11b421b80320ab4120865900a6007c513820914ce1b1cabb875d1b2236546788da1043612ac197825e8483082405c401f80320ab4b1c801f2c6d082600c82ad00a6090433786590d22223424a8a67020a08dc3639577042208243ae8cc71996335460c82778956097e1a5920083d7) (ReplayFast.packedGroup 6 0x4d404c867b01ca03bc11981e9031e0994464808f04c60ad615a8047075a407a15ac041158220fc1ba426381de232404c869f0922124c41f8345056a4e6a0c7c1d5012210a42b6825f026a03940f4818b046603bc2d8818f03220264448826326362acc35584c70842023c80f44219772362c10e8c7c84c722442d8813504c616c4047441f84322d1a1f0c223042e31ca131c4210d3e01041318ac1070f211c1bad01f06e74c8c9cd4263808e057c80f8841108e5b0a12fc6552765051652880908247048c96380910b6201ac317825e8247024409a867b292a186c46a80e503d2048c0a28a5101224c1c1b98bef0cf6186cb1e81d5085a18ac345860d04c6124c248861d269629d41d6939a828b024409a94950cf6186c07281e902464c1c1ba93af0d1616d40a24375812204d4a4a867b0c3603940f4812306e72244151c0910cf61a420f4c6590eb63a92091c09114a2024433d81e911aa53a4b1e930703aa10b404c813500820a8c30682650c7e0da41c38123285e213c55986a486d3023c56042a383aa024433d861b292a15b42da81e911aa58f42168099026a010430386450d16023c5608123134906c615181b1246e490c27892388547446488e84f1222507a604888d52c7a4c1c0ea842d026a026433d869f011e10041b9837528f24ec42da834903d2211c41f826483d3407c0f4828a84cb51bc34841e98fae21ba0e6d147247206b482041818b2a16846e24091a60e02420a1c05f0171024606a80990122010420f805f17ad02de22397188123073420f805f0cf60754294865f0b5e5d640c08877016e191404885c908463d0a05bc41f0cbe14a40e681430cf618f442c9321017e031405b8af306d102460e687710ed616bc20f865f0a5219ec0ea8a81012219120c0c1cd0b5e107c32f852901324d1c33d81d500d60a8c54086450ed61dc4048c5c9012200740c08368839b099420f805f01aa19ac3e8841f00be03543358827100a063c50b81430cf6183431581cd0ef607a20e6c41f00be035405c80990399099620f805f01aa19ac05c8857013212ec0e6c2230081050e04c80d503ca050c0e6840f083e19ec132805f03f6115c4b185d884cb103cb8d805f016e258c22b41cd8132107c02f80d50cf6073401c804704ca13749a38a132e460bf439688950a0e242a132c21f039a011c01c82650256123c80f4265839a00e413283e101aa0bf420f805f16ae541a1f0c0d505fa20ec423841f00be0264309819100fa0f848164265839a011c01c841f00be19ec24c9723203e1c94395801d04ca14bc2c692a701de1f7c08282aa8933026406a81cd0072011c01f841f00be0794247812b093203bc082807d203a41143e983430b2a4d4c34344999a9a10041f09742891f19ec2b992ba839b02640f281432e362f620a1c41f0cf605540a182330cba07344e244238ea22a94048441f81aa02649e44213815e02c462441e583ca20240f28473013219ec05c80d504463a9c109804083cb03540f2809900be4f220f2c0990cf6075406a849706721264247815305c208cc0c780b72576108c2988a37083e01040f282230c8a1844302949f0b9a15742d98173296a1f1480f855e891f026424b8e470cbe115e5eb80408673386c7534181898a2aa2082c6f10d020c6434e40eb81163d942748584813358e422b81810392071401c80e50672165c1e380eb01320414b144457830219cc52f8a8701aa37ec7bc81810ce6297c54381051c520b843b986132c7215cc39d8457043a02e222bc3f708ae199c247825300fa472c804810f006e421a339c83d030258e433995410d2a18ac2b989248ce7041406a8dfb05bd19863a987ea8c9337ac3b289c2804718443c386c50045184634087870cd517e622182d315960b3a2e9c4f52099055e8c581572e6a401a2bec5011061156e31594b08ab321ec64b4503a38e47642fb913087cb0f946018bfa896f44040ee9088895f103c7ce43938e7a0e4c3738712894b0fa424fc3e31ad9126e02084950a3d123641d93e8891318b4a62438f8c5a52da1c6ca5f26b90d5e44286732a750aee32c801905750abe220884a82c3170c2e5816085570aac80e428ba03a481c27c921684bf21dcaa04213a9d2108a0fec8910d4107e64cd8e12827b0d4409e95aa83274e2460b9400814f0acc05380d482ff29ac5398a65031a51ea053c33b03de0e3419f828b04260cec157817f071e147c02f82fd10ee006415680a70382089430c823d07b641e448481930dee25ec0c281f883270f6c11e830f11fe34fc096875d0ab6530a053c0a701624bc4343417f89120abc1c6833f0516084c19d817f0a3e00640c982ad0dee1d740fe80a701ea041c08780b1136a151c0a3823d218a3fec8c5825f1ec907f63ae86f703821a1c11e859b20fe3b8453988b1231505fe1c6851f05161044b1d817f2e5e0d5c0fe80bb81760722244c33f0561064e00c865f055a530c09d819312f50abe157838e886715fc1028666871f1a14102930704490abe1c6833f05fa0a2c109833b03a60abc28f90fb259e129400c86f70eba18ac3148841106a0ab43088d24871b4c1c9dc42dd88fe08142bd40a5814a0814257823d08fd0abe231843d06a20b741c6428b867e09ca109c33f042609ce245808c84270cfc19d821301aa0bf4244940d04e607bc8c3952d2a56))))) (q (q (q (ReplayFast.packedGroup 6 0x2af402041b787c634e20c1c6350d21045685e913b22821a6489e401bac1e006a07bc207168d031e1068219166103062658d350991021e06880f68097021c04780670a35001e02596710182012c1af804b260e115c08a80c10492012c6fd82ad08ca075418b80d5030621dc21f876d0cfe003430d92bb02ce035c30c834d07b6031cb70844b0876127400380af0ca6115421c83a31236247c468890d03c2408c172812d0b720a4c25f85ef2cca540a063c5ab018e3f0c2458c04822b092444381830cca09240258dfb055a119406a88770a7a37ac40d89c9139624744868115260e10ba08ac31b04a619fc30d92bb02ce035c54940c18492012c6fd82ad08ca03540c18877018259c433293070cfe10bc30d92bb04a6059c06b88870a7a19a46f5881b1f8a272c20589108183012c232867f0c36059c9839671049237ec15680d510ee10fc44781b72b220ac418780a7022a0f6c32585f10e42030208ac1150e42192c2fd8430822b1b6c06085f1000e10c41a683a300fa24ac48f40c18eca138c9ba94290c95012e18b80d50306092421f82dd07fe223c0db92e705620a6c14c8765009610cc1ed84e304a60ab458991b88097092444782b1062e03541ff92e7053210fc0db829b0eca0cd40c182dd10ee118453782ad0cd24dd44e389c91396234448a88f5121a22a402580c10f6e1ec42d0859b021e1d04abb83e7101604540bcc2050d0904562c890230bc5030615882990eca0cd413a842080970ac419a829905ba012c390957701b21c7c3b2898705d20a4c202840b04a209ac2b1836f06da2004096884f038a072c0bc83c32d7a1582025c765066a1edc3d885a10206166c08a87412aee261c17483e705220a4c128823b05ae0304063804b02f20f2a0c1c31701aa09241c380090eda55f41588429075e0c5c06a838700121db414c81830866094c18d83f904921d941158423039108ae0b38185055a19a440d822b08165772211c76508aa0c6c43b808300ce55dc2d0872108da19244d482ad256a5a043094183870e0fe40c186a700ca07221c3c4570492108c6fd82ad2cda029c1c3887706820ac49ba822088af221c1244423862e035412484230853221c14d4423849221dc1c383af062e035414c888f056257bc1124387862e03541d7824913962434447892905620e1c214846505320c6c2114429939624341c392e5014e0c3c124888f05620c5c06a8929084659bc2148765044110a6053830f075e1b54174442388660a6c129876508410e1e124888f05620c5c06a8929139624341d783f9087e11844a48ce3061e029c14d8765070e1f1c128842185d2036606c8224870f0d447b6882d104620d4066832d131a3c74679402586a21184012435f810a1db218bc95900a600640a495e706be0ab2124c0d52afa0bf2115c45d120e21a2100c65929224aaca5a806103fd07de1c3851f01aa0ac40fb8201044a3de42cf801912da0b7a100c211040a02e4391868483ef186415880d5070e147c0fb81c107b60d3415986d50636080423b888f07fe55f40f78437047a0a54487867913a2238c1158225062e244c1248ee2845711dc0f889050456454c05693d92105080610081f783ee55f432684178c8e1042209c091055901d619880748363084c0d884c2870f0e1c14f440997f24bcc97e4387870e08940d0805f279203521c3c20b01a90dd6511880686d3125c37a89e485470a8c0204345aece15f42e99040856b1954a5d953a8547057c56042a1a4421e34911429f8172088c06a42638446147a100c21b05bd07de16f89230235077eaf3821a836306c433e80b308b506c605880ad090d05160a287ac83232f3c0c7cbaf10f62f4200ec0910322161c2d894dd0cf616340c7800b003a103c20c8099026a0104a4e81b12a822c54a058835028a5b0c0af8368836354945218ea4835306bc0d490f283473f8c0d18fee83230644048801d11aa07dc04c81350082023c55e41918122007446a81f7031e11942078039008e00fca928613124a18acab5887708420a7c80f418f831e024433d858d0a621f0a0c7c01d03ee08cc098c5cb1249007600e8409003a19ec100858c8247084c15080ad18d500760488a51260e0244091867b0c3652542da88d5031e026409a801d026206c43ad875d032106c604888d5084104c6020805f087a10fc0af81310eba06c410b8c7c8363034452b81df20e10076b1e8009260e098c98d8091024619ec2da88d5031e104c04c81350546017c21e843f0eba3b4c00e9323268200f49cd401d8b6a1d740af804103625c8c448801d04ca036c544901e83635c8c4488a3904ca1b7c41c81b085470a8c04c809111aa023a151d63d00124c1c131931b012219ec2da88d5013204d415182b504c90a8e0488099026a0104151884310822b04023901e854758f4004930704c64c6c0ea80910246105c33d861b292a15b42da88d5031e04d404c868b0c8a181c15184c70e62407a151c041070e2b0442780470ace0d2457b886f0555098e04881230cf6186ca4a85b511aa4c1c0c78099026a010435584c715860a8c44880dd0322023c1a4901f0556211c4378ac10886111c0af419188421d6c4378347243236d46d4874319e9063e09184170122075412f94950ada4f9a0a2d505008e51e2091c091292a02440a285b50b62545c0c581910246) (q (ReplayFast.packedGroup 6 0x2d1c120822b00bb30e4017c21106e1003e1b0822b0482077c0de81bf05760ddc13585a90826125c423849908fe00bc0078b3116760b948a2926903e611f487091fd293615dc2d2889924c6499c42f83ca805f0ddc2c783d700ee128410883a314620b94889914524aa033c850805d023e254c017810d015223e48fe889b051e16944a2870705c2136a250cc2f18620cc417291fd0b4a11bc17082ac8933127409bc3db05ca04dc05790a0826f444c09b8499040e0ff45c54499826e0ff45a74497892e126424e82e507b70c2c1ed8b5886170814185449d801e08741d14499a22a07748514497a4be11fc1728b3f09270e8c1088c3088ff31b46198211168111be337860f163618ac348441386c209ac12083770456077c0df83fd0b52104c237846d2b6a30da237c6d7084654c485044138b52104c10282070dae0f6c5c584230a55104e23684132b6a2f3a209c2112b6a31c2135c1df037e195413585eb080717bc31988430d2109ae0ef865506c206f40df803d01823814991947b009e0ab43198691107a29f40d1826b0a050dd601e804f09910aee0de81df0ab60eec1158241055a1a5443b83d729260fdc446837508260aec1ec8bcf07960ccc2014413987208745af4375975e0aec1258c2e809f195402741838c5a060a1b0c49503bd0d7e108831b866a0eba185c21d196d0b863cd9254857708441028c728497087465f424183be06f40df8363292200dc00c824105760ab41b09477163509060ef81bf292200dc00d8363037a0064b6082bb055a022c58d850f274d08ae0ef81bd0cea52e430d840f045619644cc84951d4108ae0df81bd03be52e4125822b04810b3e138830b16f10af668d831b175108ae0de81df0cea186c237841b081e00ec01b82bd059e5d0411542bd86920d0c2da8f0b0d2908ae1fe803b037a077c33a861b081e00dc20d82cf092a08ac849424b837e06f40ef86750c3611bc20d840f06ba56d41a4824b05c200ec01b82cf092a2d8c3ae9093057a44248b581dd0cc50b860ef81bd297206fc120c2411ec90af652b821d0426320a125c1df037a19d430d846f0836103ca5c82bd1eca39fc01b95b5175e0d241678c73049633c215ec1df037a06fc04282418cea186c20c94152e9a0b820efc3f707fe02e40df81df057a18620efc47701aa077c1208019259e43ec156862b0c5204fc74c8374857b11dc06a89e506be03541988477037a4ffc15e847f054e104a23fc0d5043a0ff423f435f86be07da247c4ed0965033e28280ce88db1c84067445b89fe033a03ec07d019d115e2ca80ce88ab1684067443b89fa033a21cc4fb019d10ce27c80ce886313dc067442f89ea033a214c4f3019d108e27880ce87df13bc06743ed89aa033a192c4d3019d06a628080ce83470c94939402587da00920aac1a90345028e0aa80a2874f0e9c5d74189acc6062209ec3ef027908de23b8236848311dc120430b86360c2a1b7c1a106dd0d16386834481c31eec07041d185b60742210cd150b45105e370870486cf011c26584cd0bbe155c03588770c460d3419687710b0612144c2852910b617941b38848849f0d74127440b865a2632116c08304590da63708c2085570d6c9ea428b819e0aac9a0828a829327b404880d510120da406a81491012086c5ad41e5a55e01020a4c9ed1012052406a840b1c8e197c05c8211044601044918224829320244f6814903ca2d6a0a4c9ed10120524205c36901a91016b348ec287b72d041038ba887b32e5c1038b3887972d241038bb0875f31c41028cbc874732d41028c6a872b08741088c38864b452c2fb929684db077458c41958242065441793be84cb017c3d982af03310916337826480f701ec0674239916a01020c0c24519a904fe0c095e70292391c11c813f07f20c941368819014e0b6c78783950f961f84a3f4395830204fc1fc826d1032528c053426d830204fc19288770472119c231826d01431bdc050426d830209b409f432587f2111424884192d6d04fe0c08239027e02e211cc01903ca0ab20c0c2df08220fe42328181029a08e2072c0e506490a8634281f7040a59c4112418185be105c06781b101a21d7437b85bf030242ba11dc7e7179e1c2c567823b05410e1e9d693e484772b3c3c9879d2451042e0e480408213042c0848e70845708ac11d4271866209c21b7c1d303aa031e5e980c716a6080c59d4271866a0c6c68f41a783962b040204129872a069c1384125824a04a40f0436d8bba19420f0c1c303c104ae0958525019d06b62c980ce834f069c0d68fde8003000499194f50a924c9a1afc787069b21dc04643458a1a2e3208bc7790d7d032e95d861b1536032c2b38a8281973a1c4c980ca8213045c084909a85a71284169407f80fe033a18bc523068a033a174d01f019d0b9625580ce8527180430f85fe843f001c0f740cf819e0b941498c7d043e144c10b83d885cb087c448825105261c9a16ed7032e0d087e10f93bb0b6a55dc16e957907fe4a3c21f973a85bb224410f429b911a23aa14cc5c328750a4e067805f2aed033e0678d8a85230d2402d834a819f55dc067809908ee1a7c148821f052655da067d577043e11dc067869f1772088c149c9af0081033e23b82ad019e31f410e8bb88523088c5dc42518c460102124c62b2c6908ee59b821318b108ae3a58b6483c3) (ReplayFast.packedGroup 6 0x56fc1a4825d0d56505412980dd097d094e265901709b2093480a8e1b07c62ab20b6c44711ae017c02592ad017a030c32c92ab096211cc02d825302da2e5c18c8b7684a72a9c5d8416d888e235c02f804b255e006c020831d00b619d40b6887708fa0b3c5bc8253144e54ec1568409057905b622388d700be012c957801b00820c7402d8333055a05b42a68253094a2de2199c44711ae017c025805b09b60ccc5138bce89b7289c16744a587ba56c44f48e1b16fd097622388d704ba017c00d92af0692129426d804b09c70b3c1998bce89b7017c00d92ad0cea111c32c92ab09aa235c1c091ea894b129402043818cb219d402f8401070211448b444d598222bd40fd44d3948e5c0c0cb44c5a4c24a44211927488af115422b8dc4898715bc2bc4137826e2d1a25fc40f2a9d12ee214927a88ff15c494e41098212481a1edc3db08fd12de43b868b0f7d05a665c81691ad112ce0d4835509574d0494844a3a09e10c493a44a190f6335a24fc00909d5126633782952b96170c0dd87a0892f4a4493a8433209d0f9e337943902b20eea1ecc84702550eae8278393a4c2116c948435fa09e4984214927486ab10ec930419b833631243a18c82867b4a640d49282867349a4941843b20ad0cd64488d26866320bc3e3431b87e2204cb8b42ff820655ea128c1030da5092e11c851e83ef195c6fb41f5852e11a417f8cc283d315249e641199852147c4428250822f1604a2683aa8213407421491fc820b485c8fe8423240d03a6074873903ea265a064c469052e595a04dc07b091101d6198832719e1012e025809b0b6207da025c0ff061e012c0648075052e2a3c5f140c9813603fc187804b022e0f6414b8a8f282a19645e9404b81fe026c18786f104e25d04338888d0e5e03245d287810c721984200880d08860d541c9812b0f2a012a07fc21f01364f4c1af40c98e5e1afc4468c1510a21d4c594824a8137127c24c810502120c6c20083e701fe127c08284970192010403d830f021a04641118fc3042e0cf481b809b0536196422293e503d24f741568cfd1fd10a6e63682e518d503fe18d80ff05360ce4200429b820a126424f810881ff127c082831b093203fc200810881ff127c18d80c9008201ec24c902d0caa0414064975b01fe4f9415640ff86360324020807b093e0c3cbbe80ff2872500c41f879e820b0c6c0648041061e04141ec8271052e2a3c10583348227214c95c83692a0904162da831b01920c3c08280750b7e1de44578be281930c6c064873700e904260898119205503262d6829b07b209c414b8499093e0c3c0648a8f06362f4a064cab50192042224cc31b08f212620dbc3e5180606da24fc31b011d0cd654e83348933127c60744978226040408c8fd48637087c1978363024e56d418d448985ca40e2183c573060d121e21490a888a3211c348444ba1c2438c21190e4866b0cd465e4307a87215c4183443783e600dc79c4413a166428421190a8865f57e410fc41307ce0ac4197821e88271acc1f341f781720cdc0fb4403829219aa1d7c01905590e861d782110741086e10d90fb027d0f9e19880b886170c2c23f41e38ce24f5ca3e937c824f078cada812683c7078c9838270863f31c41918c4c83c757e4093d307063e049c00381e2863f0c3cabd82b3063e02e2159d3070565078e0f182b106461142093c2b1024e0cbc34943d986620cd41938cee86bf0cc41af836301710d7e167930706370d7c18d83370743087461b4385908e188a1a0c66f264d0cfe24a8040849309241dd42a1a27e48e42fb924a852b19bc32a86910b8651e42f586eb108620d40d38a6307cd08ae11592788207040c75c80d484fb012c095410382fe2b5c08141e78a6a082c227417f82fe1e1c0fb846113ce05fc3c382a082ff147c9e4805f2771040e75c810304fa0cfc3c3888f03ee0e849e4410388260d040bf827d0426034419f83d9052a38241c28fc70b6a3f2408185371f7a079cbb695e2870b0d0414a84132a3e54741c286ed0806224c0f988528807224c04795670b7a019c201429588260f6414a834102fe09f410980d11f8210dc1c2c893067e0e14a4d4437852a0d0413e80d10826417c2da918a882709f4208440389124df214aceb905290f9e265898515de069a1ecc893070a01f214ac34104fa25cc020813f014909f6aaf8787199e07da0e8c659080505fe75c817f0082074402f820b0b15074610b848682ff0f641a08eb9027e130c2a38295047a10dcb31844b10aa05fc0d88487141e073c47d95430cb659c41f3417facc6112c42a85470682130c02f81d10b160ab40bf827d0cb5100e00c954105590fe610b804087b33ae405343a38b62137428d4361887a0fe425142f1835a11b43dc42bba296451422d8fea851f12dc133909e84d74eb4acb424b8fe61c42120c43f2a4508ae367929e83e70ffc00741df88365b7c17841d794be5502060c1d903ae158202ec03d0181003e0ef81bd001e01740dfc78528290176120822b037e017412081bf04562cc4156800f03be2cec2d8869510ee0fdc1fe949307b22cdc38a83ca837f08ac0df8205049506fe1158137826e2d7a054c66f25c2142c0544137840e2eba054c55b0c1d003e1b0822b048206fc0078067011600f401b80a9093a04dc0078067011600f40ef81bf0caa100c57740a98482))) (q (ReplayFast.packedGroup 6 0x36405fc08d069a0ac444381e6817b010495786ad27ee197c23080fd1032034c05e40938006027466f813b04a1000e04980030aa601f2001c09301e24bc405f844112c64fdc04e80030a3e01dc03d8a9709ba16ac52d83168127110402f8263008201ec139809304ba3a8431589ff27d629dcbc3409384e602740a38263008201ec2d9808d09ba01dc13f809300be29dc13b427f813a010403d85b3011a2c6c54b42778082110402f81d3034e4aac55e84810c5e2bec9e24273813a098c020805f014e04ec16d8a9706020942131c09d043e001c17f86f70eba046c90c4147813a01dc220826304e6383410f8007028e115c08d871c828f5bf47d086e1099e051c35e4273813a098c046807700be010403d96fd1f421b8413984cf27d6011c55e42738b861232131c07705fe0104519807a8277040c13940f1a5e202fc220896300ee166204ec0772a92098c11c81d1049a027424081bb075e19649ae81d10d1221dcaa4813b2c1e014ca94844103a61254a0a8ea500d603c204ec263047201dc1d7865926ba0744126832f0d1221dca949549007e014c9a48e0d2c1e11040e981c902f6005c04e941500d612dc2b7863f09060a2a131d3bb0b6201ea12ec0770125094607d81b521b909361d783f3281d079e19181e7041619b43b286b10d59090633b83af0495036606c80a6802f4bc49fb8963017e04849ca8017030a0eba11ec6e7161508de6c8887b1b8d06b60d68457179d08261d08bce83ff0b940fccbc1036f1274249417d87ee3b8453984e9285a2a1208dc0a70206528a07ec1432566046a066c0d5156e0332074c3f5164e224440986cb063603f4429882d160e2be439840cd81d22e84066817d01aa22441fa81f903fe0904b0f8a57036e04b40e58a15041106de0fc80d502fa22441208a57019a07fcb0f81db036e0984104c1db01a22f0406a8bc5016642944f182e483f303340be81db02be0bec0dbc0d51122555c21f80d114ae1d740599070819b03340748ba082fb03a41288ba081d303544488aa1178a035444880e903fa05f4104804082fb03540748e1303fa06dc4488b9317a205f45e3869501f315dc2b9801c81d3035444881f907f603a407c80411782278c172808f043748dc0da903881f307e41fd843d036e0e5c06a889103b64eecafd81ff01d203e4408880d043655ac315823728a615c41b08ddd10a20ba47e7837706262a7c257423781aa03e44488bc105ca2f3c93192690f161e44930965b24bd086e56380d483f307e406a88910413278c10442158512349413f86ab271108260ff83ff01aa03e444881830ba2076c5e082e52ad618ac314862f0ca2082421f95fb0c42106c37286ed05ae0ddcb818ade8413035407c8a570eba076c06880b3214907fe1ff80d501f2224456389a483f301041018b5e836f06dc5af81f901a906de06a81b706ae2f120dbc92908ce03545e08b9304060104afd843f081a2dc20d5c099008106960d2907481672f045a380b316e1062e063804082ff1964a0a817e8027004c045417f811e0ebc0bf85a9007a29720bfc08f00a61964acd86710d221d741d7960f1c4a062c23b8209046e295c5b5817f16d9062e1d78e2500a61d74448836314ae2e9c5d4817f85ca4802029d60f00a505b605c85b10b5a0b946c840bd817a0c9c8b34153835640b20a1c0a32ce23a9c06a805f0d0a085cb38824a828305fc0a082df01a90506051811a81d303a406a814102860e4450a81a6828303a406a814102870984448955282834614074c0e9264503e6081949681d303543aa873c819b0cd406a40cb910e113a051c0a301f1031606683d4817b150c11e86ac814726bc02f80a301f2006c32c801e814703e406580e90286028c13b8153088a5494020805f017a031410d40cb81d2050c051827702a60c2422295250cb2017c05e80c501963a844f895d9070103a605184452a4a09dc0a0805f02a60c240b680e9017a0d0a0b6c05f0521038e1f481b6818b5d049ce89f0814702f402f80a3260e5d02051c0bd01f2032c0a18659042a010402f80a301c6031420083b927a6098a071c0f90286196433a816c814703e40718659028619d402080a302db114406240e3817a03e40a1804100be07fc4f888d70686100410d40a3817a03e40658069014603e40a1804107ae0312065c6590cea038a062c0f9017a097410d40a3814603e40a180bd00be4f74062816d019658f420094392bb2093417989f08197265c4dd846b0772525412682f30685031632c8675018a1dec2a586bb0242062c25380ca82db02f407c81430cb2085402f816d04c70d2c8b4416d8b6a03e2051c0f9292204840b680a304a70d3c07c424da3ce405421991ec814703e4a489525081e028c33a8659138a050c05e825d049a094c2b982e884bb017c573834a84a716c407c40a3a65e177c051424d908e0cfc10dd1eb036a40720b6d3dd01f1050e0a1806315ea260ca4841438cea52e430d8061081e435207cc143017a017c06a821b04c502f605e92af00be03e414f8040817b56fc129816d00b60974355805b00be0d2422388d7255e006c020831d255a02f40618659255612c420d867509aa037416884d929fa093480a89911c3601fc27284cf0e521482129c16d255a02f406184470cb24aac258805f003619d426a92af0082016c46b822300f2) (q (ReplayFast.packedGroup 6 0x9366048002848f28e4001424193e2000a11cd505000508aeaa28002844b4eec00142218c46000a10fd1a5000507d6b07800283df57ec00141edaa4a000a0f3d52900050796aa0800283b7572c00141cfaa76000a0e6d5c100050706ab580028363526400141afa922000a0cac941000506369f3800283134eb40014179a6ba000a0bad39700050586965800282bb4f4c001415ba5f6000a0a9c66f0005051e3388002828719540014141911a000a09fc675000504f62d88002827716b4001411b910a000a08ac8910005044634a800281fb1a4400140f18d1e000a075c68d0005038e345800281b31a2400140d58cb2000a069c6570005032e8fe845b203903266598118818b000c29486710cae13041ce40c3892a000a053c45d08b2328c09e8cac812328ec0014077835e413a010c0030c7a18bc31b842b0c82008202dc19b042e295a026c5b5000500d62b4940a802b000c32c84472556000c0298035004600542008003088e0a5c0e981110c8218dc31e86590d1e00863489415096d0056001805b002a014c04893bf088e435401a8023052e01dc053846904b2008402640bd8dba1b9442740218006109419683cf01b6008445b800300a612e405d4021865a036c42d89bb00d601e443b802110a501364528807009901de001805b002a014c04893bf0cb2111c1568035052e074c03b82a10e3250047a283c081234abc00180530082000c0298023006a095c200806500de024200ac003088e19649558003006a014c00a800900e601bc0b083ba802b000c6958035002a172c09080bd280220bca3440bd800619bc38c871b0c2d02ee04880408173182c03c40a58746000a03bd4151375012e4db80a4806b000c22386592556000c05d80bd009600d4029805b0cb201dc9f5939502c2292c3524077800602e405e804b006a008c02980a700ed02ee957800300b600d40298199004602f402580410186000c029804100b600d401182ad01762d42061ca97014e3f9a05fc571162102f60018053004600d420040bb844633f205cc00300a60792025c003006a008c02980a7000600d405c86710046014c223805b0cb21004047947121aa29a42d8806100ce21dc9eb96b102fe0104156804b05422d4434d81148173000c338802300a6111c14b805b03a6100404796cf28e243542d8806100ce1614b5885870c820ab417b842d05d60a82053c0e307c9029630981cd055a1e7c21482e0806b000c2238659006a4aaa050ccbf0942335204ec457035a2f0203cc52105d100d600180790006562c0018053013a4e5401a80a11c2e2bd435240a180062bd443b846900a6111c14b805b0cb2074c05083cd109e10942f385e104fa1a243ad86450ad60c32050c46906b20f0c0ca9407085a057403884bd00d50276001803500a619649578041012250540474091952e029a026d2ad000500d6001846900a6111c14b865903a6024404e81f5085a22941d985d107621f3c15680a1108e09f40f6815b009a210c423803519f1013614b82bf2a120c1201ac04d072e0b6c04780c900ce0afc53e822b03460b8428186d90069028600181d300a6111c04e8aa103e900d601a86fb04aa23b4247409d8006024423480530cb218f431b809d0bd2210ca9d409d90b610943668889272a03141ea86ab01b620f4417809d09d60ba204eca6900050246001846900a6111c32c81d3012207d49ca84250c6e0f5441e86908123000c23480910c6e027441e953a813b10941ea8af51c060dfc1348ef48123000c95781d3052e11a42238359012202740ba86e728a61ffc16392ac813b000c14b844703a60ecc2ef891704c2196416b8a55013a4d740018447052e19640e9868901da19142b59520813b000c42494f10d29024ea0a80028123000c32c86ab282a132a046cae90f82381a03cc0c3255901de54b902c80471aa4001c00301a9005e48b86970255001e4db8009298d000e0a080790a3e008c17e80170006001c241820522520892003c01703b6000c01183ff0176008c003821f00ee0d743b682470121005e001802307fe001c10f82fd031201e43428093075e090429f8909031a005c29492f1065225ec274861301d620ec2a88104802f008c342881908c6017c1a680a08007008c1ff8007043e01dc00b875d0dee02343428093000640840c681b9049d023601180070dee1d7410f81db0362034408d9096802f01dc1ae8023002e1a140c4808d05660ed2046c6850046001c0bc82251bf60ab40e78077056207c40468221120207ba048c09122cd005e2208e0d002d0246011800700ee0d7405240238122008a03bc09d0d0a07040488079017201dc28f409d83b607042088091017201e428f8007023659b2048c07905fa11dc44a840310ba04641d7821d0d09023611281430c3101e610b8685013a01e410582170d0a027402f808d01220ab41a6857f0196017cad883dd1996386c2bd409d8446008e01182b0812302449dc407999be01e404982390416027403c8093017a08e4156800300be023c1578265159a3faa05ec7b300f1029e0a98fea813b299c03c4093862a01e602f811b000e4abc224400380060ebc03c824a80ef43ec003813e800701e404980d70006027403b805f049a010436180bd255e040c05f80a68127000c04e807700be024c12680410d864abc05e8103014e) (ReplayFast.packedGroup 6 0xddc79c82c70076061c10481f9000a11b48c680d72b5a0efc1e28297085a0b1408280e903b248ea06bc46d2cb6059c3ae874100d615d4147830f05720b141a482f108d226a421688d9078602f43ab85b701ae2bc461c4145804e0bbc54880dd0eba045414a80e12326014c01a817d2cb63ce40c981d9007608240fc83db05ca11b48c082672385038604780268177009c06e84d105ce02d601a808e8053009c01480dd05ce02d40474029804e2a4407040278052069ca9980272cb604aa013c0e301b200a40d3953310ee01ac05d80270ae605120fdc47906f9009e0d3953301ba1d0401380790b6e109a0a2d65b00f102ee0e480ba8053037443b806b108e09b4071802900f205140fd86e909b107ee423826d01b2037401480790ae621dc035811501c61d740a2822f03f608e44dd939a847315a407180d91086211c08a887700d613a4540823914c2031c1ed820903f202ac172846d2076470c1349180845f06ec261836f008105163a081e1004f009c2614029908e09b4421883d01ba00a42a795330dce17440a281e10eae514c2bc873305b249cc94b911d252a4a4c8c686ff0fe208bc36c82f885b30b64219828323050b66828905320aa3fdc16c8fde85f30dac26f42d98dfa08bc368836b17e909b609581ab2ec9077e20781de81c309e407082f48113054c0a180888357050c0bc40a5814a016c0d58180805f06040178a56848f088c1be40c7818e3462050c0a110f60dc211ec42920a107fe0ff813506920d2c9838053030704dc1ca837c826b07fc38486ab0d6e04541ff818303a2269411e8147026a1634123965b06ee09b2163c0631a5a022a11ec1ff07fe04544d287090d561adc1ff81cb29fa072408a8183028e04d42c682472cb6159c11e42b381a6131a158c21d190d09b673f823d86c212bcafa4205828e073a0ffc7dd0fbe0442083c1cb020e09b20ecc1d92485061e0c3823c83b3108c91b4187873e08441028c748153076416c40a594ae08140cd4055906e2104122403783fe0f6a01ac153006e00d402a8111056602a4052851110761832054c037006a0154045803b056202d417c82b302fa0c6408881f30282027456c918a806f07cc0a9806300ce0194492862b01fa00dc5249272806f48e413a91c6806b07cc0548085006e00ec01c817d038a061c8ba8035247250e41d24035806a182c91c4035a48648e43028034830f07cc0548039038a00dc042817d0076061c30294390c1600d49648281054b099c8e8418d822a214201ac1530e1a00d4061804d054a1cc418e831b022a10545b98e510695061e01d9183010a05f40c382cd04ce471a0c3c03b24e605661409182815301540458519014901560a98055031a2bb49704055807a02a43778055058d02a65879183161e07cc91c8417161e00f414080a90116019418240a98502105c0a98b0f0106145405482b3030e0564182c26723910bb65cd82e502762f0216fc3ad063a2b4212ac89b11de0952009c5a523f9002e005801285974464889842322390a662119298835b054c0d642858b860c120d6c143053102d60bc818d016a0c8c1598153035a04ac0dc860f00ce0294a16423d87962d820d6c11110760b7c05a81b9028205e4069818d06463e84b2d40b5822202d442082cb0566054c088818d016a20d430686e5065a0c9c0f9919302f2034c11e82eb044a0504aca875d28a606b41d080a5050a11541c185f90e062b720d6c2eb031a464c1ed817901a62f0405281ad05ca462c92c828124690b2e05a86e502220cb419381f3038a464c542817901a618c401d837902f608940a082e92b2a1d7406e840b0596466c23a40b5865a0c9c0f981c502f2034c0c6823d02a60acc511811107220bb401d884f0c1602d2176c15310760bb4306432d864e05e4069815302220acc0a0832d10761834288965a865b06340bc80d302220504b2e832703e6071411e832d109e513413c432d8222050419381f3038a05e4069818d047a146c305884f017a5872193c17901a606341939765065a5bf207bc0f716bd0cb60e58329908e0442193c1cb07b20442191c0471cdd0496696819f09920494027431d8dbe036c4264287a40e48341f791fc84f309e492b9255085e497a13cc27924d6108c93e427987de10e493940e984f20a1c8c6400381d2000a15bc2b7000505fe0bf800280a7014c001431b896e000a18cc3e700050c5624c8002852b0a54001405d80ba000a054c0a9000507460e88002862711bc00141bf837e000a124c2490005075e0eb800284d709ac001430d870a000a027c04f00050c261ba80028227044c0014305a9a6000a181c3410005078e0f180028603278c00141f783ee000a17fc95500050bf63d9800285f72b1c00142f9a99a000a0c1c18300050bde26b8002848b091400142f5a762000a00dc01b00050bae9d38002828b0514001425f84be000a15ac2b500050806100800285d3524c00142df871a000a16bca8b00050b46593800283fb07f400142c7870e000a15ecafd00050ace2ad800285630e3c00142af85f2000a14fc2f50005089e113800285230d8c001428b8d8e000a144c6b9000509fe181800284fb226400142778b4e000a09ac135000509ce5d2800284cb1b24001426395f2000a12eca41000509666fb800284af26c400142519346000a127c9a10005)))) (q (q (ReplayFast.packedGroup 6 0x4a050c0a504da0282009c0b900c2004c9828147039e16a406d83d303e6214206dc1d1014a09b4104818701b60284147401384da04440a380a501720ab40e88c2d1c0a073c104803724d20b841a9801280c3029403081c1001e04440e28185014a09b400781c502220d2405c82ad26f615c408e81350241061609e942d2936019ca6e41358a32101a030d49d00c259c474280a504da0d240078111038a50b428c812190a653f42ba411d814a09b41a482a1023a11e416740db806e495205cc03503ca13443d340a5814a0892054c0d301e1029609e80a5018602e2052c1b1015207cc0528c2d01b604d49cf40b9814a0ebc05c8121015a06c4054843f0676526c23281ee824302a405c8573014a0ebc1bb81470242104a05cc0a9014a0ebc1bb80b903e6061407a83d3031906160a380a9024308ac2d440f5889603d420940b9822a02ce0a380c3016502a60d880a5075e02a406180b9012604f4180862f0c62050c0958317091613840e581c90242011c3b68163033e0e2439a40b9818602a408a83ff031a214c0e581c904c2513403c40a9815209b408a83ff03620c7417d81ff0e6102a6054850d044902a638680a50af214fa052c26d014a0bec08a83ff063a5394052811503ca18ac13682fb075a4592052c2fb015200d4268811503ca18ac49281b9030a02e40f98853294a022c465803b014a10fc0f78419095e0e2c9d240a584da02a406180b903e6045401a84d103ca18ac4928185011600ec77082fd0eba0d840528214817300d426881530286170c0ed94850a5a06e42f640a987fe07240e580c301520bec0c6889d017102a60e4818502f2054c0a185c301520eda0bcc62f004205e215cc14301260ae2161c1e103e6071215cc0c30e890ade026811080b71d7402d90b481b71b7c06d81151099080608a80b384fe033201cc20100720bbc25a949c815b02cc15b8213015a320a15bc0b3042633fa03ac27105a601d2159c0d301f908de11b8dc48533050c049429597fa2cea0d2d06d034a3f2a043c343010d09b6026826c851f0a649344283839600f479c41e3a726078a13dc12b04f2134401a426d828204420d5c0c3035616a2133c27b20360a0c907423d845e031a11dc2170195046608c887b184d08e60218047035d08d60af9381087a4bb2117c0cd03b3082c10b8c38819b03345a341b79c023e5422d8f60836b0d2c30a83488197032c645410b9f8608ea000c07702160004218927e8003000403b84a324dd042e00080770946412203bc001092e000403b835e820f04ec0204077a9e2413c85a810b223e051c0da8847035e01dc08341b58dc206ce0e782b301f9042e09d836881930da40d340c584960322000c001018a12a41d540c5a09e06dc00081b30e1a031425480911f3221dc423806b248a130c0da810a836f07040d9c0c50ae6000425480910286439c0d980fb14e106ce0a180010952024453880c501c615cc00090e701aa1c3402684a9012204042569021148e03444db82c30366510caab8731075a0c7452f83ff15c106ce0a180d507c2010404c81b705ca0c2a062d04f000210ec93f409181a604ecade40019f32000411781d901a6051c09d852901220adc021822110ee4a44370870d25b214241b393b30b8a1b042c48579055a0c3406287630a8a141c0d981c71076309c125811907a20c843d884210cd226b443341d980020764117cfaf1ed61b8424241d980020764930822f264626ec0038a28845f3e642b4825f095507ee0e4883f108e075a0ecc1fb03b20d5492d41fb83b200047cc81fb045e097c9a084b3250907ee00081fb045f001c94841fb8c5a00047cc929126820da41d441d980023e6481e90591c161b840ec84c70996050c00489b7276615a40bc41d98dc2382c7cc8147027614a40488043099a0c0c11089950b110006000904e835319440a385690bb9064e09d8569289a097c44e81e08003064c38f80011376307a000c1a924fe3e640a980010506463a0c9c71f0725060609d84c882fb01fc82a41458186381209cd28320ae10c493d41318286034ca7c412da42e10e48fe40e9a0ae4a6422d926881c349dc11e926281af49a425d90568197321440d8c6081770604101819a800b050400240a7a42e4074219920680cb0d6c9b4402983b248e2013c0cb242d001608a8027000a0384014949d00c250b400781c4805302ec00280e12a5e037408a811b00ca00a415688332cb61d74029820908da068a014c1150eba03840298027152200a405d800503f2046c0c3806501c6036404e874110ee01ac3098b1b124a560401a8817107620d40e2863b07b6076401c82e50c9e04e422180e901ae113422f80a681d304c4104809d01ba1d040748235145e1d8c0fd87b481d34f2ca4d8a2e81af26a44d592b512ae114c432406581c205f41568029000a0fdc0e2875d00a602ec07180d9004e045408d8877030e19a442a8209007204b4548809d0e8250b47b2806501ae11b41e88763102e1ebc43040d783f216dc2e6858d0eae592429383db0b820b9432785db1ebe189a002c0272696009c002808e817b30341118c70800b05140138063017600a406c952f01ba045408d8005260e05dc962931b106602f43ab85b7046600ecb2d83490ae900160a28027017600a406c8115023621dc3ae805305de2a4406e806b2cb6) (q (ReplayFast.packedGroup 6 0x2602881f304da211c4228009000e06ec12782212cb64d0400080d70e1a15cc2bc963901b50146028808f108e0884020807b20ae211c028805700ed02566e78dcd10f6365203bc2210082051c07e80d507c1015e423822100ba023c028804100f620fc0be814706520fd4160827f039e4d042448057288603e411d405783b20102028c847056e014402b849b011e211c41f80c719ee01da028c05700a20ab424d808f108e094c04a83f1083a2d4403f8fea812b100412b8077832204b202bc84701650146423805105fa04740664051908e0adc0288149032101460478847025a126a004c0090026023a015c20509910026004800782720ce4003833d20ad001e003815304ca03ac0699340800f08840034009a29e0024074805720ae4a64015813b253210cc93d8fa900d606a4424402ba0ae10cc93d8fa900d615cc38b813b032643a40209323137613ac2b8919723b64a7401586fb05c60142039c13b03261d2202bc00901d2055402380e9009a415c94c843300f649ec5e7812f00ee1e2423f40098012134406b804d00ae0ab408084072545015e3708153036500b6052824a801300b4004927b266604ec096810c805b453c82b927b0ae643a408f9269005a01cc4dd89b723b604ec2b8929d05c61c04028807f00810146118805103a20ab452390b701e6025406f8057117e05bc4784073809a1c340968a3d009a01cc1d692a280e71c3482b8817109a01cc8ed826f14020d1490f407380e602ac083412d80fe415a08fc13b298d04360fd8040820b01c409541018bee453a07ac28b0123074c2a881ed035e11140f4828c81173e5c70184331eed018e7ca8f7508663802019c029040a041c0c0803d008e0d6c55e4029811601e4165808f006609e41d780f5006601e40f9802908f202941d7801300c6024207ac07902020434225841302760e0a048cb3b03ba0512045c08b00f100ce03c803b005200cc045c071011d00ee0f9808e806709e409682ad020a01341eb8135223a49cc92f83ed064a00cc8c6813711ca22e413c812d055a49cc1f68079020a01341a482db01225aec17984130896025407a80de8067497c01980791a7600ec8e88349069639fc045823105b60afc2258063082602548a5811f073209520a2c8cb082504de1b2899d047d04d609a815907ae01e401d8564826b01e4047842307ae01e479c803b050245fa096c07902430294047407580f20d2c03a80a6823b034c0f2411184ce462a087d4f5130a08d2065c20b04062d02060ccfd02d1003e052826d0692020c00740b9814a09b41a48083001e0422048c02901220a0413a915708464552048c2a5231901d603a8761179d02361a48471036900c604680310ba90216095804d0692009e013808384e2138a040d555285d017600c8877009a015402e823713ee07e202ec0a500822f0443b8147042e056c07e4059887a0fec2308351105e1cfc1988405112d015643b8049828e09fa01ac91700923824377873d07fa0164221818904d6054412e8cdb0b8e56ac02281c6803321dc088400f803202140074019806a163c00c81ab0259003e01a858f03e600640388f39001e015448b916703e601c479c850b006a163c00c82f5032a3b04040405583e601c479c80350b1e0064007850b0572004c0f98055079215d4061873c80ab00d42c781f30032213c0618a1c806b00d409e920c806b00d409d920c806b07cc01a8071050500d601a8019020a26ec00981bd15c500d600c8071006a01742688104803301c405281f300320ab4061803523263814268828502fe0f6c02a85d680330514041801900e202948fe80b90186024401b40b9810617d461691fd03e647ac143801900e202941369671059a46a405c85d705ca210441b921f04b233dc0698236817359c48fe80a5017221042f78d951076046c90e839b0196087417640b9814a487c10f847b1b29024615a88410bdd020e28c920d0b1e020c28b81aa8107020c288808523fa163c17580c303c6424c29c810f1781020e13680c30139003e095851b0182020c042920d014a09b400791eb23fa485c57182810e36459c3a386e90122486429b879d1b8901c60dc8012808b01c4136819f02ea089c0c493bd046651fa00bc013014a005c0e481c302a605241898a7307fa061c050943901721e842e585c302c601149cd40b982f2004c08882f703ae064c074401788da02e400981c907fa070c00b8143029e047441e81c0823b0ab400981a313764e6cac380010186036a05cc0130392211c0fd8205002d019e14c8017802607241fb83fd038602e408e801700ce04f418b4067a8720294061813d03f2019c0ab4017827a005a08ec0130392211c18040b987fa5b3415683f7017220fca7689b714fa1e7c13487ef0a0502e623680a52296413403e811d01722e5c0b88b52823b296459840b9840e2d7a030d3cd1139004e03080a5023a06fc00940678b3604da009c01300ce07cca1b4013802602e441d8061014a184c08ec3af030502e600980c3000a051c03080b9055a56042d484c501b70294136818303ea07ac0298a568173006403080a503050186061949d027e186c207806101aa014c7504061ace204fc6ef8e85014a09b41a481f3038a52741c1861b01320f1c0ef8609055a07cc0098c2d10760472009c06106f6044409e81110276) (ReplayFast.packedGroup 6 0x3413f80e9025601e402e85730056510c03d84890196332a00ac147022a0aca001c115000620bc0c6831d109a09b417d80590e621c34128862080070454110811500060adc00e4003828e0054001802d022a09fc05280d1148e1bcc012898305ba04a200ec1152d720072015c147040100760a38015005a045413f875d015a02ec85a4015828e00b4230811504fe0294a21801d05a207f4248826d054610fc4b780ad00b5000e01981150442057409e82630076093400a802b28a6000a00ac0a5002900ee08a8221014a01a40cb953d0de600cc09e82630eba0054001c147022a09fc05284d300060d6c016802b0d6a133c154805c80670294032802d00062b02015c461022a0c74429818d0dd60f0c03c812b027a43e2001c147014a0d6c08a827f05564d6416481030005004e00981c8804709b46e24017814a09b4982834710de07440689092802b5b3c341400d800e4d0432888528013051c06181f3062e04ac17580a5000e05740b0800902ea4c1ca4e82c30692263c2c083230215002617580a50012001c0ae80670411002600384dd16360922003c009000e003418b81ab04f1003600a80a5000e002401d8079001a013400b81d1075e0a44029814b009e08e4189802702e60a740bd401780760054006804d260e002400383fd00f2245c1fb80a50412005c9cd81bb267201bc35580c3098e0c540924015801a008c00a802b0482031a017cc730ab23252015c0150046001c004803b001a510c08a954b027601e40268041007a02ec24b4015800e002401d8079002a04540f38551008600aa00ac007001200ec0458079002a0144048815301b200ca00ac03b001a00bc9838014805f00240038a0900f100560038009007601e4011803d001a0054017403d809a051c2db94d4805f013401784968047001c004803b00f2003401e8023009d014609f8090809f022c09d80d500c601e40269323028e15b407680e700c20db40278015016e0faa027c0790eba5c9403a402383ce008c2a89724807b04ec00380090076013c0538079007a003423181150116018c02681470ada15dc07780ed06da2124a0492e904861d743c7404f800e002401d8079007a0fec48b800d05e64e6a01ec00d027603bc0c5400d800e0024039800d03e6431c25a80f9007a00a200ec11503ed003609d8009000e01cc026806b00ee04fc045806300f215b40308007001201e4031808b00e601340358077027e15b41b6801d001a13242e3804e803b00240038073009a01ac03b8577057a03e42b6813f00c601e402884c70d5e173c18d8849003a0ef40f04051809a0b4402840778116018c03c976d2a7a051c09d856d0992050c9d993cd1db60782039c13b009a00ec03580070012051c0398050803b4ef400e877680e7010408a944304fe08f2035c00700120294028c3490106029a018c877039d009e0028a570001001e003807700a2009c047806b0ae601344dd80090062021404384010ae202fc03985bb06962bfc20e407382760dec0398040810f15cc02689bb08d215c40da80be80ef0144013808f000e01ac2b9800907ea00b4a21819900e70ab40b582ba80a30024003806b004e023c4dd813b06e5009e00381f307ee0ebc03589bb001204ec02880d1148e13ac3558989004e0afc9cd405180d615c409d800703e60ff41fb80a50ae601344dd800900e6009c1a4808d260e01dc028805d012a0644172807d207101de0a181f30012014443b81c080a301440744027814a0134183802680e704ec48b8571014a15cc02689bb00e60c1c1a581b5095e04bc06e849e80e702941a4808322d101ae0618009007604ac0038749264609cc04e8310806b064402e809b0129001e26880b5000e00d4061809900a3001406d8000806b001c01a883d09a202d4071887700d6050408a8153018613a42b485730ae200140208a8100020dbc555949d018e2984017403582a602a400484d1016a04ac0038141013a4c8c27384e9006a02ac0ab403589a202d40038141001204ac991809d022a00d41f8943902ad00d60048401006a0d2c1a49727002a031a01ac12b264602740884007800e0894003857328860294110804105fa054c0ec8200800f00d426880b502a60024110804100a2001c09580eb05ae01742aa81310ca222740008c8f157e14ec0d24051806a00240a484d1016a0884020804d0ad2014403f836f00e6050c12f82290062512442440738ca22124701807280a308840db80e900ba01fc701848904be025201ac00904420144136809d13c250e426880b504f600d40ab4051844200240a98051264601dc0e7865080ef2784a1c84d1016a212404b80310325014604c81d109a202d40a4805701d10026423883f00ee0914028826d108e0884b2d80a5001220fc1fe81f300ee021c0c8807d07ee0ab405086e12682132c10f8d2d0f3d0286028826d108e0884b2d80a5001220fc1fe81f300ee021c0e880b9260e015a043c14715aa21c4436829f081e106c283834905aa1b84ba0810880ef0024028884704420294136965b00ba07cc000809d028e0fdc0e8883f0e1a26e439886e300ee26dc3608a47014221c4436829f095e15c40438a568143051c052826d032203fc03e901d0c860d2c1a485690ae212bc14b963080ef0144004884703a2052404c8057814a09b410480a1030d))) (q (ReplayFast.packedGroup 6 0xe403182e5214a00440114001801221dc1108003004a00040ea8253000a002c0078099000e00346ca804100ba0e9c01a82e515924282003c00704420134028400f90ee0814001887700160884129800d001e004c02e83a700c60b94850802704b25274a2694dc804f21dc110800d0006001c13b9393006a00fc0e580608027003c43b8221001a000c005805d00c60b94931926710be3692007c87704420034001800b00be001c129800f0e3e01741d3806305ca495c2bb90e100262134400806d12a200c406740138aee4c1c4de846b00c9003e005800700522144a528717289a1604a4388328017001c1108149057a33dc40f8507022e0c74583800d0051001600c80088003002443b8301004a002443b8221000e004c428831d00025dcc064400180120094005800710ee004c428831d0442000c01980270e1a1c24070804f000a000482a878b10be00f2005c8770026001c428831d0016023c019870d03fd002e00988770016001c428831d011e00cc387800e801721dc00388510442013c43b8221000e214418e840f00661c34047800b0036003cb7981ff25b9004e0038877044201540098037008e0524015831d033a013c0b24037800e00345839772802721dc1108013040a0032009c055000e21dc1108003002601e418e805304fa207c0ce85070a5e00dcb2f83a70095014e02a804680973f2c24390a080270154009402f81823faa012c00910ee00bc0248877008e009c01282af000e012c42840258032011c0128013004e052443b8221000e0034025802880270064a26801280970c740194013800e000c00980c6808f015c00180c6805f00240298020804b21dc1024019827a0062010c00310ee094c010802e8047008c0258024803b0074023803a80cf052412b8198806b09b401a406584da4fe2031c26d0129018613680c480bf09b404e400580fa001202dc21300090166136825a809709b45f3402f84da00ba023c32b000901160588004807b09b46d1403984da1d7201bc1470b1900c607d8004804b09b46774021843a001200fc26d068d007619b800480231d0c6784009800609b400e8011028603540698209003e008401880088043001413680d501a602f4020401f84da00140a180d50562364a004c00504da4c1cb388099024e034c6e2801f027a0c04004804b006e008403881052d060094575403783e60f62004c005024e050c069873d006e07cc423800914f200948b44037ace2050c069801302ee00840388047008a1472010c0d3001e069a00fc26d028618ac069809d000e0b9400f80e324ae227418481a6803f050c0698020803b0014008814301aa034c00e801f043a325c018c05305d2046c09e800d006e49a200fc01d1b4a014c1be401d800a004406a801d043a084461c80050022034c00e822300820cdc10e8099055a19a4b38809910ba00440a180d50a66319464489c910360a9c2e088a718ba0ff400981670bf9007600880d3003a007c020401d800a085c00e401f800a0df4983885d0022050c0698d91024e0264b38803d0b360ab433485c1003a02bc6908d6d26ea206c4e389c911a2229c8118d4907fa004c01c8167027a053430180e51a01007606a8c728023000c008837d0022000c00e8c73000a09b498380310022007c0618093013a001c0e68003042e010400980992ce20ab46d0803982ce369400280af0ca619a46908d6d26ea206c32489c71392255c45380390a8218942fe403988460a4a018c26d000a00440618003003a0df4983812707f20c7a008c00504da030c00e821d0422088c0208011066e049c61b4011828e001404980c30422087400f80f1039a00746a885f3000a084410e8c39000a0874629800504da087464a800504da088c0208099055a59c410e809d0eca0044632819b054e192462e871f05721674644802905ca15c4931401f803a030c00280031b220874641401d828e007c00e813b02c10076002801d0082000c0518246803f030c00f8005003a01040188ccb00be088c6ca401f828e024c00f80f08063082c002401f800a0074061804100f60a2c001801f007240e4111816c803f000c123800580062ebc13680c3000a01040188099178e07c402c801f086a11dc5e7930700a62e140c783df17a1014e4e082bd0aee0ba200fc0d500a6007a018c0c3000a010400d80f680430034934400584da00840d080c3178a050c0188ba104322d1c1068b5f04a60bfc52b80048063107c0188021178a016c136828917a2074c0d080c31c362e4c1ee82ad13f606b404f8a5701120002018c147004200c45e2402184322d1c010805b841a2d7a010c14701aa17440d080c3178205d4010809305ca00e407a80070435001604980050072000202cc20f16bd0116022968c80a3050c089404f84da596a026c1430451012e09e822c808709b408c403d814a365201dc26d1a1100ce1368730805b02946c8402782362092012c26d0691007605282908037029400d826d03a2030c14880d50126009c0388437035d005609182951781000e00182fb000d000e0a38115039e0bec0a3802d0006045413f80a5002a09b400e808102be555408781fd262e0b7c203804a803b00b40908ac0802b06340168115002a003400e802b004a510c07c822480570f4c0144025802a051c08a802d04fe08ba00ec147022a) (q (ReplayFast.packedGroup 3 0x88400b400790ee088402e4003800e001402188770442000c01c805d00c60064006803505ca5c7c93090a100b2011443d803a800f00140218877000609f400e801f060201fc047901c800b21dc180800310ee08840068005003600b406880151b2a0b94850400590ee08840068003000a010403f800701a200548508fcb0536020483681331b29001e020807f000621dc129808f0016095c033802e800b21dc1108003000a001c02480148017000c43b800d0069001643b830100060524110800500820034b8f8034800f21dc18080031b2a088400690a105ca0172002c003029221dc1808221001a006c00a80d1005a) (ReplayFast.packedGroup 0 0x2443b82050002002443b800300360014003805b0016008400d80568017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38513 : (runProg 6 (evenMask 217) (s38513,get4 s38513 0) p38513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,Z6806,(R u1 Z3 1)⟩,⟨Z776,Z4050,Z7647,Z776⟩,⟨(R Z1460 u84 84),(R (R Z4989 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2214 u44 44),(R (R Z6002 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z163,(R (R Z3290 u60 60) u62 62),Z6959,Z163⟩,⟨(R u20 Z1004 20),Z4352,(R (R Z7799 u44 44) u108 108),(R u20 Z1004 20)⟩,⟨Z1639,Z5161,Z1639,Z1639⟩,⟨(R u109 Z2424 109),Z6198,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3531,Z7221,(R u16 Z361 16)⟩,⟨Z1193,Z4692,Z1193,Z1193⟩,⟨Z1837,(R (R Z5497 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z545,Z3762,Z7525,Z545⟩,⟨Z1347,(R Z4821 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2022 103),(R (R Z5700 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z6588,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3028 124),Z6824,(R u65 Z31 65)⟩,⟨(R u16 Z793 16),(R (R Z4116 u62 62) u126 126),Z7673,(R u16 Z793 16)⟩,⟨(R u93 Z1493 93),Z5047,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6038,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3326,(R (R Z6994 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4416 u62 62) u126 126),(R (R Z7831 u44 44) u108 108),Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5220 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z6266 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3578,(R (R Z7277 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1210,(R Z4738 u72 72),Z1210,Z1210⟩,⟨(R Z1868 u108 108),(R (R Z5540 u62 62) u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u20 Z2647 20),Z6470,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z565,Z3818,Z7565,Z565⟩,⟨Z1380,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1380,Z1380⟩,⟨Z2049,(R (R Z5748 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2854,(R (R Z6642 u44 44) u108 108),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3089 124),(R (R Z6849 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z926,Z4176,Z7711,Z926⟩,⟨(R u93 Z1529 93),Z5091,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z283,Z3390,Z7084,Z283⟩,⟨Z1134,Z4516,Z1134,Z1134⟩,⟨Z1755,Z5267,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6368,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z491,Z3639,Z7347,Z491⟩,⟨Z1242,(R Z4761 u72 72),Z1242,Z1242⟩,⟨Z1946,Z5599,Z1946,Z1946⟩,⟨Z2734,Z6502,Z2734,Z2734⟩⟩,⟨⟨(R Z612 u80 80),Z3875,(R (R Z7590 u44 44) u108 108),(R Z612 u80 80)⟩,⟨Z1401,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1401,Z1401⟩,⟨(R u45 Z2084 45),(R (R Z5809 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,Z6717,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3232,Z6889,(R u65 Z115 65)⟩,⟨(R Z986 u84 84),(R (R Z4247 u62 62) u126 126),(R (R Z7749 u44 44) u108 108),(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),Z5131,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2381 u126 126),Z6136,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z325 u39 39),Z3471,(R (R Z7130 u44 44) u108 108),(R Z325 u39 39)⟩,⟨Z1158,(R (R Z4583 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u103 Z1798 103),Z5434,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z509,Z3690,Z7500,Z509⟩,⟨Z1310,(R Z4783 u72 72),Z1310,Z1310⟩,⟨Z1973,(R (R Z5652 u62 62) u126 126),Z1973,Z1973⟩,⟨(R Z2786 u126 126),(R (R Z6542 u44 44) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z696,(R Z3990 u72 72),Z7629,Z696⟩,⟨Z1419,Z4922,Z1419,Z1419⟩,⟨Z2172,Z5956,Z2172,Z2172⟩,⟨Z2886,Z6759,Z2886,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2972 u60 60) u62 62),(R (R Z6811 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u16 Z781 16),Z4066,Z7654,(R u16 Z781 16)⟩,⟨(R u29 Z1474 29),Z5002,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z6010,Z2232,Z2232⟩⟩,⟨⟨(R Z189 u72 72),Z3299,Z6965,(R Z189 u72 72)⟩,⟨(R u20 Z1008 20),(R (R Z4363 u62 62) u126 126),Z7807,(R u20 Z1008 20)⟩,⟨Z1647,(R (R Z5176 u62 62) u126 126),Z1647,Z1647⟩,⟨Z2469,(R (R Z6208 u44 44) u108 108),Z2469,Z2469⟩⟩,⟨⟨Z365,Z3538,Z7233,Z365⟩,⟨Z1198,Z4706,Z1198,Z1198⟩,⟨Z1847,(R (R Z5504 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z550,Z3771,Z7537,Z550⟩,⟨Z1353,(R Z4826 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2027 103),Z5712,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,(R (R Z6602 u44 44) u108 108),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3032 124),Z6829,(R u1 Z36 1)⟩,⟨(R u16 Z797 16),Z4130,Z7678,(R u16 Z797 16)⟩,⟨(R u93 Z1497 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z251,Z3335,(R (R Z7002 u44 44) u108 108),Z251⟩,⟨Z1111,Z4450,Z1111,Z1111⟩,⟨Z1712,Z5242,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6278,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3593,Z7311,(R u65 Z447 65)⟩,⟨(R u20 Z1214 20),(R Z4746 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5550,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2662 124),Z6475,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3826,(R (R Z7571 u44 44) u108 108),(R u16 Z570 16)⟩,⟨Z1384,(R Z4852 u72 72),Z1384,Z1384⟩,⟨(R Z2055 u39 39),(R (R Z5759 u62 62) u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2858,(R (R Z6650 u44 44) u108 108),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R Z3099 u108 108) 124),Z6858,(R u65 Z71 65)⟩,⟨(R Z931 u84 84),Z4187,(R (R Z7715 u44 44) u108 108),(R Z931 u84 84)⟩,⟨(R Z1552 u126 126),(R (R Z5100 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z293,Z3422,Z7096,Z293⟩,⟨Z1138,Z4526,Z1138,Z1138⟩,⟨Z1760,Z5293,Z1760,Z1760⟩,⟨Z2522,Z6380,Z2522,Z2522⟩⟩,⟨⟨Z497,Z3647,(R (R Z7370 u44 44) u108 108),Z497⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4767 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1951,(R (R Z5606 u62 62) u126 126),Z1951,Z1951⟩,⟨(R Z2758 u62 62),Z6512,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3883,Z7599,(R (R Z616 u80 80) u108 108)⟩,⟨Z1406,(R Z4894 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2121 109),(R (R Z5845 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,Z6723,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3237,Z6906,(R u65 Z125 65)⟩,⟨(R u20 Z992 20),Z4314,(R (R Z7753 u44 44) u108 108),(R u20 Z992 20)⟩,⟨(R u93 Z1590 93),Z5138,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z343,Z3493,(R (R Z7157 u44 44) u108 108),Z343⟩,⟨Z1171,Z4608,Z1171,Z1171⟩,⟨(R u103 Z1809 103),(R (R Z5452 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z518,Z3710,Z7506,Z518⟩,⟨Z1323,(R Z4803 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2004 103),Z5657,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2815,Z6550,Z2815,Z2815⟩⟩,⟨⟨(R Z719 u80 80),(R Z4006 u72 72),Z7635,(R Z719 u80 80)⟩,⟨(R u20 Z1430 20),(R (R Z4935 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2183 u108 108),Z5976,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2890,Z6771,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2987 124),Z6815,(R u65 Z23 65)⟩,⟨(R u16 Z785 16),Z4078,Z7662,(R u16 Z785 16)⟩,⟨(R u93 Z1485 93),Z5014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z6020,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u124 Z3309 124),Z6974,(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1015 20),Z4376,(R (R Z7818 u44 44) u108 108),(R u20 Z1015 20)⟩,⟨(R Z1655 u80 80),(R (R Z5185 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6224,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z369,Z3547,Z7243,Z369⟩,⟨(R u20 Z1202 20),Z4720,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6452,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3799,(R (R Z7548 u44 44) u108 108),Z557⟩,⟨Z1357,(R Z4834 u72 72),Z1357,Z1357⟩,⟨Z2041,(R (R Z5723 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2845,Z6618,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3044,Z6834,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4145,Z7686,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5064,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z263,Z3353,Z7012,Z263⟩,⟨Z1119,Z4470,Z1119,Z1119⟩,⟨Z1735,(R (R Z5256 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6353,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z471,Z3613,(R (R Z7325 u44 44) u108 108),Z471⟩,⟨(R u20 Z1218 20),(R Z4751 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5579 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2677 u84 84),Z6486,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z577 16),Z3843,Z7576,(R u16 Z577 16)⟩,⟨Z1389,(R Z4858 u72 72),Z1389,Z1389⟩,⟨(R u103 Z2061 103),(R (R Z5781 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2862,Z6658,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 (R Z3103 u108 108) 124),(R (R Z6865 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z936,Z4207,Z7722,Z936⟩,⟨(R u29 Z1556 29),Z5110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3452,Z7106,(R Z297 u72 72)⟩,⟨Z1143,Z4539,Z1143,Z1143⟩,⟨Z1765,(R (R Z5305 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6392,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3653,Z7489,Z501⟩,⟨(R u93 Z1281 93),(R Z4772 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R (R Z5615 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2772,Z6524,Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3892,(R (R Z7612 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1410,Z1410⟩,⟨Z2136,(R (R Z5855 u62 62) u126 126),Z2136,Z2136⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3260,Z6912,(R u65 Z129 65)⟩,⟨(R u20 Z996 20),Z4326,Z7775,(R u20 Z996 20)⟩,⟨(R u93 Z1594 93),Z5144,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6178,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3505,Z7183,(R Z347 u72 72)⟩,⟨Z1179,(R (R Z4666 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1821,(R (R Z5462 u62 62) u126 126),Z1821,Z1821⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨Z531,Z3722,Z7511,Z531⟩,⟨Z1335,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1335,Z1335⟩,⟨(R u103 Z2009 103),Z5667,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z6558,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z724,(R Z4028 u72 72),Z7639,Z724⟩,⟨(R u124 Z1443 124),Z4969,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2187,Z5984,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3011,Z6820,(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z4102,(R (R Z7668 u44 44) u108 108),(R u16 Z789 16)⟩,⟨(R u93 Z1489 93),Z5020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6028,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3318,Z6979,(R u1 Z201 1)⟩,⟨(R u93 Z1076 93),Z4402,(R (R Z7822 u44 44) u108 108),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6246,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3572,(R (R Z7258 u44 44) u108 108),(R u16 Z373 16)⟩,⟨(R u20 Z1206 20),(R Z4733 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1863,Z5533,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z561,Z3813,Z7552,Z561⟩,⟨Z1368,(R Z4840 u72 72),Z1368,Z1368⟩,⟨Z2045,Z5742,Z2045,Z2045⟩,⟨Z2850,(R (R Z6634 u44 44) u108 108),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3082 124),(R (R Z6841 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4152,(R (R Z7698 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5071 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6070,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z270,Z3382,Z7027,Z270⟩,⟨Z1125,(R (R Z4506 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1750,Z5262,Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6359,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z481,Z3620,Z7342,Z481⟩,⟨Z1225,(R Z4756 u72 72),Z1225,Z1225⟩,⟨Z1937,Z5587,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6494,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,Z3856,(R (R Z7581 u44 44) u108 108),Z593⟩,⟨Z1394,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1394,Z1394⟩,⟨Z2068,(R (R Z5788 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2866,Z6676,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 (R u93 Z3150 93) 109),Z6869,(R u1 Z100 1)⟩,⟨Z980,Z4220,Z7742,Z980⟩,⟨(R u29 Z1566 29),Z5118,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6126,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z308,Z3460,Z7113,Z308⟩,⟨Z1147,Z4551,Z1147,Z1147⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6401,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z505,Z3674,(R (R Z7494 u44 44) u108 108),Z505⟩,⟨(R u93 Z1293 93),(R Z4777 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5643,Z1969,Z1969⟩,⟨(R Z2782 u126 126),Z6536,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3978 u72 72),(R (R Z7616 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,Z4911,Z1414,Z1414⟩,⟨(R Z2157 u44 44),(R (R Z5868 u62 62) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2882,Z6743,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3272,Z6948,(R u20 Z158 20)⟩,⟨(R u20 Z1000 20),Z4336,(R (R Z7779 u44 44) u108 108),(R u20 Z1000 20)⟩,⟨(R u16 Z1623 16),Z5150,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2420 109),Z6186,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z357,Z3515,Z7206,Z357⟩,⟨Z1184,Z4680,Z1184,Z1184⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,Z3739,Z7517,Z541⟩,⟨Z1342,(R Z4815 u72 72),Z1342,Z1342⟩,⟨(R u103 Z2015 103),(R (R Z5678 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z6578,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4042 u62 62) u72 72) u126 126),Z7643,(R Z771 u80 80)⟩,⟨Z1451,Z4979,Z1451,Z1451⟩,⟨(R Z2210 u44 44),Z5992,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2933 113),Z6800,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2968 u60 60) u62 62),Z6807,(R u1 Z4 1)⟩,⟨(R u16 Z778 16),Z4051,Z7651,(R u16 Z778 16)⟩,⟨(R u29 Z1469 29),Z4991,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,(R (R Z6004 u44 44) u108 108),Z2215,Z2215⟩⟩,⟨⟨Z176,(R u124 Z3295 124),Z6960,Z176⟩,⟨(R u20 Z1005 20),Z4354,(R (R Z7802 u44 44) u108 108),(R u20 Z1005 20)⟩,⟨Z1641,(R (R Z5163 u62 62) u126 126),Z1641,Z1641⟩,⟨Z2435,Z6200,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z362 16),Z3533,Z7227,(R u16 Z362 16)⟩,⟨Z1195,(R (R Z4702 u62 62) u126 126),Z1195,Z1195⟩,⟨(R Z1840 u44 44),Z5499,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z546,Z3763,(R (R Z7532 u44 44) u108 108),Z546⟩,⟨Z1348,(R Z4822 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2024 103),Z5701,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2833 103),Z6592,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3029 124),Z6825,(R u65 Z32 65)⟩,⟨(R u16 Z794 16),Z4119,Z7674,(R u16 Z794 16)⟩,⟨(R u93 Z1494 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),Z6046,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3327,Z6995,(R u65 Z233 65)⟩,⟨Z1095,Z4422,(R (R Z7832 u44 44) u108 108),Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3585,Z7307,(R u65 Z440 65)⟩,⟨Z1211,(R Z4739 u72 72),Z1211,Z1211⟩,⟨(R Z1869 u108 108),Z5541,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2649 u60 60),Z6472,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z3821,Z7567,(R u16 Z566 16)⟩,⟨Z1381,(R Z4848 u72 72),Z1381,Z1381⟩,⟨Z2050,Z5749,Z2050,Z2050⟩,⟨Z2855,(R (R Z6644 u44 44) u108 108),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3091 124),Z6855,(R u65 Z68 65)⟩,⟨Z927,(R (R Z4182 u62 62) u126 126),(R (R Z7712 u44 44) u108 108),Z927⟩,⟨(R u93 Z1531 93),Z5093,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6082,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3395,(R (R Z7088 u44 44) u108 108),Z290⟩,⟨Z1135,Z4518,Z1135,Z1135⟩,⟨Z1756,(R (R Z5275 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z492,Z3642,Z7348,Z492⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4763 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1947,Z5602,Z1947,Z1947⟩,⟨Z2750,(R (R Z6506 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3880,Z7591,(R (R Z613 u80 80) u108 108)⟩,⟨Z1402,(R Z4875 u72 72),Z1402,Z1402⟩,⟨(R u109 Z2110 109),Z5810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,Z6719,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3233,Z6893,(R u65 Z116 65)⟩,⟨Z988,(R (R Z4248 u62 62) u126 126),(R (R Z7750 u44 44) u108 108),Z988⟩,⟨(R u93 Z1581 93),Z5133,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z340,Z3475,(R (R Z7138 u44 44) u108 108),Z340⟩,⟨Z1167,(R (R Z4584 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1800,Z5436,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6407,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z510,Z3691,Z7501,Z510⟩,⟨Z1315,(R Z4799 u72 72),Z1315,Z1315⟩,⟨Z1974,Z5653,Z1974,Z1974⟩,⟨Z2787,(R (R Z6544 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z714,(R Z3991 u72 72),Z7631,Z714⟩,⟨(R u20 Z1421 20),Z4926,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨Z2887,Z6763,Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2975 124),Z6812,(R u65 Z20 65)⟩,⟨(R u16 Z782 16),Z4071,Z7659,(R u16 Z782 16)⟩,⟨(R u29 Z1477 29),Z5007,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z6012,Z2235,Z2235⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3300,Z6966,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1009 20),(R (R Z4364 u62 62) u126 126),Z7808,(R u20 Z1009 20)⟩,⟨Z1650,Z5177,Z1650,Z1650⟩,⟨Z2475,Z6210,Z2475,Z2475⟩⟩,⟨⟨Z366,Z3539,Z7238,Z366⟩,⟨Z1199,(R (R Z4714 u62 62) u126 126),Z1199,Z1199⟩,⟨Z1848,(R (R Z5508 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6446,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z551,Z3793,(R (R Z7539 u44 44) u108 108),Z551⟩,⟨Z1354,(R Z4827 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2028 103),(R (R Z5715 u62 62) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2842,(R (R Z6604 u44 44) u108 108),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3033 124),Z6831,(R u1 Z38 1)⟩,⟨(R u16 Z800 16),Z4134,Z7679,(R u16 Z800 16)⟩,⟨(R u93 Z1498 93),Z5058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z255,Z3339,(R (R Z7009 u44 44) u108 108),Z255⟩,⟨Z1114,Z4456,Z1114,Z1114⟩,⟨Z1723,(R (R Z5245 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6286,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z455,Z3594,(R (R Z7313 u44 44) u108 108),Z455⟩,⟨Z1215,(R Z4747 u72 72),Z1215,Z1215⟩,⟨(R u109 Z1905 109),Z5555,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),Z6476,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z571 16),Z3827,Z7572,(R u16 Z571 16)⟩,⟨Z1385,(R Z4854 u72 72),Z1385,Z1385⟩,⟨(R u103 Z2057 103),Z5760,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2859,(R (R Z6652 u44 44) u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3100 124),Z6862,Z87⟩,⟨(R Z932 u84 84),Z4194,(R (R Z7716 u44 44) u108 108),(R Z932 u84 84)⟩,⟨Z1553,Z5103,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6090,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3430,(R (R Z7100 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1761,(R (R Z5296 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6382,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z498,Z3649,(R (R Z7377 u44 44) u108 108),Z498⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4769 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1954,Z5607,Z1954,Z1954⟩,⟨(R Z2760 u62 62),Z6516,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3884,(R (R Z7605 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1407,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2875,(R (R Z6724 u44 44) u108 108),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3246,Z6909,(R u65 Z126 65)⟩,⟨(R u20 Z993 20),Z4316,(R (R Z7769 u44 44) u108 108),(R u20 Z993 20)⟩,⟨(R u93 Z1591 93),Z5139,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3496,Z7169,(R u103 Z344 103)⟩,⟨Z1172,(R (R Z4615 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z3716,Z7507,Z519⟩,⟨Z1327,(R Z4804 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2006 103),Z5658,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2816 103),Z6552,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4008 u72 72),(R (R Z7636 u44 44) u108 108),(R Z720 u80 80)⟩,⟨(R Z1436 u60 60),Z4961,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2891,(R (R Z6772 u44 44) u108 108),Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z2988 124),Z6817,(R u65 Z24 65)⟩,⟨(R u16 Z786 16),Z4079,Z7663,(R u16 Z786 16)⟩,⟨(R u93 Z1486 93),Z5016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),Z6022,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z194,Z3310,(R (R Z6975 u44 44) u108 108),Z194⟩,⟨Z1042,Z4378,(R (R Z7819 u44 44) u108 108),Z1042⟩,⟨(R Z1656 u80 80),Z5186,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6226,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 Z370 16),Z3553,(R (R Z7250 u44 44) u108 108),(R u16 Z370 16)⟩,⟨Z1203,(R (R Z4730 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1856,(R (R Z5530 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,Z3800,(R (R Z7549 u44 44) u108 108),Z558⟩,⟨Z1358,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1358,Z1358⟩,⟨Z2042,Z5734,Z2042,Z2042⟩,⟨Z2846,Z6620,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3051,Z6835,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4146,Z7687,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z267,Z3359,(R (R Z7016 u44 44) u108 108),Z267⟩,⟨Z1121,Z4476,Z1121,Z1121⟩,⟨Z1736,Z5257,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z472,Z3614,Z7332,Z472⟩,⟨(R u20 Z1219 20),(R Z4753 u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨Z2681,Z6488,Z2681,Z2681⟩⟩,⟨⟨Z579,Z3847,Z7577,Z579⟩,⟨Z1390,(R Z4859 u72 72),Z1390,Z1390⟩,⟨(R u103 Z2062 103),Z5782,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2863,Z6660,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 (R Z3104 u108 108) 124),(R (R Z6866 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z941 20),Z4210,Z7733,(R u20 Z941 20)⟩,⟨(R u29 Z1557 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6120,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z298,Z3454,Z7107,Z298⟩,⟨Z1144,(R (R Z4546 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1773,Z5306,Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z502,Z3660,Z7490,Z502⟩,⟨(R u93 Z1286 93),(R Z4773 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨Z2773,Z6526,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3958,(R (R Z7613 u44 44) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,Z4904,Z1411,Z1411⟩,⟨Z2145,(R (R Z5858 u62 62) u126 126),Z2145,Z2145⟩,⟨Z2879,Z6736,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3261,Z6913,(R u65 Z130 65)⟩,⟨(R u20 Z997 20),Z4332,(R (R Z7776 u44 44) u108 108),(R u20 Z997 20)⟩,⟨(R u93 Z1595 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z6180,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z354,Z3506,Z7187,Z354⟩,⟨Z1180,(R (R Z4667 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨Z2575,(R (R Z6422 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z533,Z3733,Z7513,Z533⟩,⟨Z1336,(R Z4812 u72 72),Z1336,Z1336⟩,⟨(R u103 Z2010 103),(R (R Z5670 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z729 16),(R Z4030 u72 72),Z7640,(R u16 Z729 16)⟩,⟨Z1445,Z4974,Z1445,Z1445⟩,⟨(R Z2188 u108 108),Z5986,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2921 113),Z6794,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3018,Z6821,(R u65 Z28 65)⟩,⟨(R u16 Z790 16),Z4104,(R (R Z7670 u44 44) u108 108),(R u16 Z790 16)⟩,⟨(R u93 Z1490 93),(R (R Z5027 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3319,Z6984,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4406,(R (R Z7823 u44 44) u108 108),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5211,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6250,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z376,Z3574,(R (R Z7265 u44 44) u108 108),Z376⟩,⟨(R u20 Z1207 20),(R Z4734 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1865 u108 108),Z5535,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),Z6462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z562,Z3814,Z7553,Z562⟩,⟨Z1369,(R Z4842 u72 72),Z1369,Z1369⟩,⟨Z2046,Z5743,Z2046,Z2046⟩,⟨Z2851,(R (R Z6636 u44 44) u108 108),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3083 124),Z6842,(R u65 Z64 65)⟩,⟨Z883,Z4164,Z7699,Z883⟩,⟨(R u29 Z1508 29),Z5072,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z273,Z3384,Z7056,Z273⟩,⟨Z1127,(R (R Z4508 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1751,Z5263,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6360,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z486,Z3632,Z7344,Z486⟩,⟨Z1229,(R Z4757 u72 72),Z1229,Z1229⟩,⟨Z1940,Z5591,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,Z3861,Z7582,Z594⟩,⟨Z1395,(R Z4867 u72 72),Z1395,Z1395⟩,⟨Z2070,Z5798,Z2070,Z2070⟩,⟨Z2867,Z6680,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 (R u93 Z3151 93) 109),Z6873,(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4234,Z7743,(R Z983 u84 84)⟩,⟨(R u29 Z1567 29),Z5122,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6128,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z321,Z3462,Z7117,Z321⟩,⟨Z1148,Z4553,Z1148,Z1148⟩,⟨(R Z1791 u39 39),Z5422,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z3677,Z7495,Z506⟩,⟨Z1304,(R Z4779 u72 72),Z1304,Z1304⟩,⟨Z1970,(R (R Z5645 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2783,Z6538,Z2783,Z2783⟩⟩,⟨⟨Z671,(R Z3980 u72 72),(R (R Z7617 u44 44) u108 108),Z671⟩,⟨(R u20 Z1415 20),Z4916,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2158 u44 44),(R (R Z5871 u62 62) u126 126),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2883,Z6750,Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z159,Z3273,Z6950,Z159⟩,⟨(R u20 Z1001 20),Z4346,(R (R Z7781 u44 44) u108 108),(R u20 Z1001 20)⟩,⟨(R u16 Z1625 16),Z5152,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2421 109),Z6190,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3527,(R (R Z7208 u44 44) u108 108),(R u16 Z358 16)⟩,⟨Z1187,(R (R Z4686 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,Z3756,Z7521,Z542⟩,⟨Z1343,(R Z4816 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z6580,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4043 u62 62) u72 72) u126 126),Z7644,(R Z772 u80 80)⟩,⟨(R u124 Z1452 124),Z4980,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2211 u44 44),Z5994,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2934 113),Z6801,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2969 u60 60) u62 62),Z6808,(R u1 Z12 1)⟩,⟨(R u16 Z779 16),Z4054,Z7652,(R u16 Z779 16)⟩,⟨(R u29 Z1470 29),Z4997,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z6006,Z2230,Z2230⟩⟩,⟨⟨Z182,(R u124 Z3296 124),Z6963,Z182⟩,⟨(R u20 Z1006 20),Z4356,Z7803,(R u20 Z1006 20)⟩,⟨Z1643,Z5172,Z1643,Z1643⟩,⟨(R u16 Z2455 16),Z6202,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z363,Z3534,(R (R Z7231 u44 44) u108 108),Z363⟩,⟨Z1196,(R (R Z4703 u62 62) u126 126),Z1196,Z1196⟩,⟨(R Z1844 u44 44),(R (R Z5501 u62 62) u126 126),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z547,Z3765,Z7533,Z547⟩,⟨Z1349,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1349,Z1349⟩,⟨(R u103 Z2025 103),(R (R Z5703 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2835,Z6596,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3030 124),Z6826,(R u65 Z34 65)⟩,⟨(R u16 Z795 16),Z4122,Z7675,(R u16 Z795 16)⟩,⟨(R u93 Z1495 93),Z5050,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6050,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z244,Z3328,Z6996,Z244⟩,⟨Z1107,Z4426,Z7833,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6270,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3589,Z7308,(R u65 Z441 65)⟩,⟨(R u20 Z1212 20),(R Z4740 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1870 u108 108),Z5547,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2659 124),Z6473,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z567,Z3823,Z7568,Z567⟩,⟨Z1382,(R Z4849 u72 72),Z1382,Z1382⟩,⟨(R Z2052 u39 39),(R (R Z5752 u62 62) u126 126),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2856,(R (R Z6646 u44 44) u108 108),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3093 124),(R (R Z6856 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z928,(R (R Z4183 u62 62) u126 126),(R (R Z7713 u44 44) u108 108),Z928⟩,⟨(R u93 Z1532 93),Z5097,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z291,Z3399,Z7090,Z291⟩,⟨Z1136,Z4519,Z1136,Z1136⟩,⟨Z1757,Z5280,Z1757,Z1757⟩,⟨(R u113 Z2519 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z495,Z3644,(R (R Z7355 u44 44) u108 108),Z495⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4764 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨(R Z2755 u62 62),(R (R Z6508 u44 44) u108 108),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3881,Z7596,(R (R Z614 u80 80) u108 108)⟩,⟨Z1403,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2115 109),(R (R Z5812 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z6720,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3234,Z6896,(R u65 Z117 65)⟩,⟨(R u20 Z990 20),Z4251,(R (R Z7751 u44 44) u108 108),(R u20 Z990 20)⟩,⟨(R u93 Z1582 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3488,(R (R Z7152 u44 44) u108 108),(R u103 Z341 103)⟩,⟨Z1169,Z4596,Z1169,Z1169⟩,⟨Z1801,Z5438,Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z511,Z3707,Z7503,Z511⟩,⟨Z1321,(R Z4800 u72 72),Z1321,Z1321⟩,⟨Z1975,Z5654,Z1975,Z1975⟩,⟨Z2796,Z6546,Z2796,Z2796⟩⟩,⟨⟨Z715,(R Z3994 u72 72),Z7633,Z715⟩,⟨(R u20 Z1424 20),Z4932,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2180,Z5964,Z2180,Z2180⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2976 124),Z6813,(R u65 Z21 65)⟩,⟨(R u16 Z783 16),Z4074,(R (R Z7660 u44 44) u108 108),(R u16 Z783 16)⟩,⟨(R u29 Z1483 29),Z5008,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z6014,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R Z191 u84 84),(R u124 Z3307 124),Z6971,(R Z191 u84 84)⟩,⟨(R u20 Z1012 20),Z4366,Z7811,(R u20 Z1012 20)⟩,⟨(R Z1653 u80 80),(R (R Z5181 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u108 108),Z6212,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u16 Z367 16),Z3540,(R (R Z7241 u44 44) u108 108),(R u16 Z367 16)⟩,⟨Z1200,(R (R Z4715 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1850,Z5516,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6448,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z3794,(R (R Z7546 u44 44) u108 108),Z555⟩,⟨Z1355,(R Z4829 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5716,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3034 124),(R (R Z6832 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u16 Z803 16),Z4138,Z7681,(R u16 Z803 16)⟩,⟨(R u93 Z1499 93),Z5061,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6058,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z261,Z3351,Z7010,Z261⟩,⟨Z1116,(R (R Z4462 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1733,Z5247,Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6349,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3595,Z7320,Z459⟩,⟨Z1216,(R (R (R Z4749 u62 62) u72 72) u126 126),Z1216,Z1216⟩,⟨(R u109 Z1906 109),(R (R Z5575 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2668 124),Z6478,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z573,Z3829,Z7573,Z573⟩,⟨Z1386,(R Z4855 u72 72),Z1386,Z1386⟩,⟨(R u103 Z2058 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2860,Z6654,Z2860,Z2860⟩⟩⟩,⟨⟨⟨Z88,(R u124 (R Z3101 u108 108) 124),(R (R Z6863 u44 44) u108 108),Z88⟩,⟨(R Z933 u84 84),Z4198,(R (R Z7717 u44 44) u108 108),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5104,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6106,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3437,Z7101,(R Z295 u72 72)⟩,⟨Z1141,Z4536,Z1141,Z1141⟩,⟨Z1762,(R (R Z5301 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3651,(R (R Z7380 u44 44) u108 108),Z499⟩,⟨(R u29 Z1255 29),(R Z4770 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5608,Z1961,Z1961⟩,⟨Z2763,Z6518,Z2763,Z2763⟩⟩,⟨⟨Z618,Z3885,Z7606,Z618⟩,⟨Z1408,(R Z4897 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2128 109),(R (R Z5848 u62 62) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2876,Z6726,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3258,(R (R Z6910 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z994 20),Z4318,Z7770,(R u20 Z994 20)⟩,⟨(R u93 Z1592 93),Z5141,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3498,Z7177,(R u103 Z345 103)⟩,⟨Z1173,(R (R Z4616 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1818,Z5459,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z3718,Z7509,Z522⟩,⟨Z1328,(R Z4806 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2007 103),(R (R Z5661 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2817,Z6554,Z2817,Z2817⟩⟩,⟨⟨(R Z721 u80 80),(R Z4012 u72 72),Z7637,(R Z721 u80 80)⟩,⟨Z1440,(R (R Z4964 u62 62) u126 126),Z1440,Z1440⟩,⟨(R Z2185 u108 108),Z5980,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2892,Z6774,Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2997 u126 126),Z6818,(R u65 Z25 65)⟩,⟨(R u16 Z787 16),Z4080,Z7666,(R u16 Z787 16)⟩,⟨(R u93 Z1487 93),Z5017,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z6024,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3314 u126 126),Z6976,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4379,(R (R Z7820 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨(R Z1657 u80 80),(R (R Z5188 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6238,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z371 16),Z3564,Z7251,(R u16 Z371 16)⟩,⟨Z1204,(R (R Z4731 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1857,Z5531,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z559,Z3810,(R (R Z7550 u44 44) u108 108),Z559⟩,⟨Z1359,(R Z4837 u72 72),Z1359,Z1359⟩,⟨Z2043,(R (R Z5736 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2847,(R (R Z6630 u44 44) u108 108),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3079 124),Z6838,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4147,Z7689,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5068,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z268,Z3373,(R (R Z7017 u44 44) u108 108),Z268⟩,⟨Z1122,Z4494,Z1122,Z1122⟩,⟨Z1737,Z5259,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z475,Z3617,(R (R Z7336 u44 44) u108 108),Z475⟩,⟨(R u20 Z1220 20),(R Z4754 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1934,(R (R Z5582 u62 62) u126 126),Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6490,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3848,Z7578,(R u16 Z582 16)⟩,⟨Z1391,(R Z4863 u72 72),Z1391,Z1391⟩,⟨(R u103 Z2064 103),(R (R Z5784 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2864,Z6664,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 (R u29 Z3121 29) 45),(R (R Z6867 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z962,Z4211,(R (R Z7734 u44 44) u108 108),Z962⟩,⟨(R u29 Z1564 29),Z5116,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3455,Z7110,(R Z299 u72 72)⟩,⟨Z1145,(R (R Z4547 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1774,(R (R Z5308 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6397,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z503,Z3671,Z7491,Z503⟩,⟨(R u93 Z1287 93),(R Z4774 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z5623 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2776,Z6528,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3974 u72 72),(R (R Z7614 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,Z4908,Z1412,Z1412⟩,⟨Z2154,(R (R Z5862 u62 62) u126 126),Z2154,Z2154⟩,⟨Z2880,Z6740,Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z139,Z3263,(R (R Z6925 u44 44) u108 108),Z139⟩,⟨(R u20 Z998 20),Z4333,(R (R Z7777 u44 44) u108 108),(R u20 Z998 20)⟩,⟨Z1604,Z5147,Z1604,Z1604⟩,⟨(R u109 Z2412 109),Z6182,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3510,Z7202,(R u16 Z355 16)⟩,⟨Z1181,(R (R Z4668 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1824,(R (R Z5471 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,Z3735,(R (R Z7515 u44 44) u108 108),Z536⟩,⟨Z1337,(R Z4813 u72 72),Z1337,Z1337⟩,⟨(R u103 Z2012 103),Z5671,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2821 103),(R (R Z6574 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z750,(R Z4032 u72 72),Z7641,Z750⟩,⟨(R u124 Z1446 124),Z4975,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6795,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3023 u60 60),(R (R Z6822 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u16 Z791 16),(R (R Z4114 u62 62) u126 126),(R (R Z7671 u44 44) u108 108),(R u16 Z791 16)⟩,⟨(R u93 Z1491 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z6032,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3320,(R (R Z6985 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z4414 u62 62) u126 126),(R (R Z7829 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5217,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6254,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z406,Z3575,(R (R Z7272 u44 44) u108 108),Z406⟩,⟨(R u20 Z1208 20),(R Z4736 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1866 u108 108),Z5537,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,(R (R Z6466 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z563,Z3816,Z7556,Z563⟩,⟨Z1370,(R Z4844 u72 72),Z1370,Z1370⟩,⟨Z2047,(R (R Z5745 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2852,(R (R Z6638 u44 44) u108 108),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3085 124),Z6843,(R u65 Z65 65)⟩,⟨(R u20 Z894 20),Z4170,(R (R Z7705 u44 44) u108 108),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),Z5088,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z281,Z3385,Z7057,Z281⟩,⟨Z1132,Z4514,Z1132,Z1132⟩,⟨Z1752,Z5264,Z1752,Z1752⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z488,Z3633,Z7345,Z488⟩,⟨Z1231,(R Z4758 u72 72),Z1231,Z1231⟩,⟨Z1943,Z5593,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6498,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z599,Z3866,Z7583,Z599⟩,⟨Z1396,(R Z4871 u72 72),Z1396,Z1396⟩,⟨Z2073,(R (R Z5800 u62 62) u126 126),Z2073,Z2073⟩,⟨Z2868,Z6713,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3211,Z6882,(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z4236,Z7747,(R Z984 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3464,(R (R Z7121 u44 44) u108 108),(R Z322 u39 39)⟩,⟨Z1154,Z4556,Z1154,Z1154⟩,⟨(R u103 Z1796 103),Z5426,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6404,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z507,Z3679,Z7496,Z507⟩,⟨Z1307,(R Z4780 u72 72),Z1307,Z1307⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨(R Z2784 u126 126),Z6540,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z682 16),(R Z3982 u72 72),Z7618,(R u16 Z682 16)⟩,⟨Z1416,Z4917,Z1416,Z1416⟩,⟨Z2170,Z5919,Z2170,Z2170⟩,⟨Z2884,Z6753,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3274,(R (R Z6952 u44 44) u108 108),(R u20 Z160 20)⟩,⟨(R u20 Z1002 20),Z4348,(R (R Z7797 u44 44) u108 108),(R u20 Z1002 20)⟩,⟨(R u16 Z1626 16),(R (R Z5155 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6192,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z359,Z3528,Z7215,Z359⟩,⟨Z1190,(R (R Z4687 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1831,Z5477,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z543,Z3758,Z7522,Z543⟩,⟨Z1344,(R Z4817 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2019 103),(R (R Z5696 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6584,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4044 u62 62) u72 72) u126 126),(R (R Z7645 u44 44) u108 108),(R Z773 u80 80)⟩,⟨(R u124 Z1455 124),Z4981,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2939 113),Z6803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2970 u60 60),Z6810,(R u1 Z18 1)⟩,⟨(R u16 Z780 16),Z4056,(R (R Z7653 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u29 Z1473 29),(R (R Z5000 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,Z6008,Z2231,Z2231⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u124 Z3297 124),(R (R Z6964 u44 44) u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z1007 20),(R (R Z4362 u62 62) u126 126),Z7804,(R u20 Z1007 20)⟩,⟨Z1645,Z5174,Z1645,Z1645⟩,⟨(R Z2456 u44 44),(R (R Z6206 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u16 Z364 16),Z3536,Z7232,(R u16 Z364 16)⟩,⟨Z1197,(R (R Z4704 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1845,Z5502,Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6442,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z548,Z3767,Z7534,Z548⟩,⟨Z1350,(R Z4825 u72 72),Z1350,Z1350⟩,⟨(R u103 Z2026 103),(R (R Z5707 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3031 124),Z6828,Z35⟩,⟨(R u16 Z796 16),Z4124,Z7677,(R u16 Z796 16)⟩,⟨(R u93 Z1496 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z247,Z3333,Z7001,Z247⟩,⟨Z1108,Z4442,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5233 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2499 49),Z6272,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3591,Z7309,(R u65 Z446 65)⟩,⟨(R u20 Z1213 20),(R Z4741 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1871,(R (R Z5549 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2660,Z6474,Z2660,Z2660⟩⟩,⟨⟨Z568,Z3825,Z7570,Z568⟩,⟨Z1383,(R Z4850 u72 72),Z1383,Z1383⟩,⟨(R Z2053 u39 39),Z5757,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2857,(R (R Z6648 u44 44) u108 108),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3096 124),Z6857,(R u65 Z70 65)⟩,⟨(R Z930 u84 84),(R (R Z4184 u62 62) u126 126),(R (R Z7714 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),Z5098,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩⟩,⟨⟨Z292,Z3413,Z7095,Z292⟩,⟨Z1137,Z4520,Z1137,Z1137⟩,⟨Z1759,(R (R Z5283 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6378,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z496,Z3645,(R (R Z7363 u44 44) u108 108),Z496⟩,⟨(R Z1251 u72 72),(R (R (R Z4766 u62 62) u72 72) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1950,Z5604,Z1950,Z1950⟩,⟨Z2757,Z6510,Z2757,Z2757⟩⟩,⟨⟨(R Z615 u108 108),Z3882,(R (R Z7598 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1404,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2116 109),(R (R Z5816 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2873,Z6721,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3235,Z6905,(R u65 Z118 65)⟩,⟨(R u20 Z991 20),Z4252,(R (R Z7752 u44 44) u108 108),(R u20 Z991 20)⟩,⟨(R u93 Z1583 93),Z5137,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3491,(R (R Z7153 u44 44) u108 108),(R u103 Z342 103)⟩,⟨Z1170,Z4604,Z1170,Z1170⟩,⟨(R u103 Z1808 103),(R (R Z5441 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3708,(R (R Z7505 u44 44) u108 108),Z512⟩,⟨Z1322,(R Z4802 u72 72),Z1322,Z1322⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨(R Z2810 u39 39),Z6548,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z718 u80 80),(R Z3998 u72 72),Z7634,(R Z718 u80 80)⟩,⟨(R u20 Z1427 20),Z4933,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨Z2889,Z6768,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2986 124),Z6814,(R u65 Z22 65)⟩,⟨(R u16 Z784 16),Z4075,Z7661,(R u16 Z784 16)⟩,⟨(R u93 Z1484 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z6016,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u124 Z3308 124),Z6972,(R (R Z192 u72 72) u84 84)⟩,⟨(R u20 Z1014 20),Z4374,Z7816,(R u20 Z1014 20)⟩,⟨Z1654,Z5183,Z1654,Z1654⟩,⟨(R (R Z2483 u80 80) u108 108),Z6218,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z368 16),Z3542,Z7242,(R u16 Z368 16)⟩,⟨Z1201,(R (R Z4716 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1851,(R (R Z5519 u62 62) u126 126),Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6450,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z3795,(R (R Z7547 u44 44) u108 108),Z556⟩,⟨Z1356,(R Z4833 u72 72),Z1356,Z1356⟩,⟨Z2030,Z5718,Z2030,Z2030⟩,⟨Z2844,Z6610,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3035 124),Z6833,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4142,Z7684,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5062,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6060,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z262,Z3352,Z7011,Z262⟩,⟨Z1118,(R (R Z4463 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1734,Z5253,Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z466,Z3596,Z7324,Z466⟩,⟨Z1217,(R Z4750 u72 72),Z1217,Z1217⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5577,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2671 124),Z6480,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3830,Z7575,(R u16 Z576 16)⟩,⟨Z1388,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1388,Z1388⟩,⟨(R u103 Z2059 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2861,Z6656,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 (R Z3102 u108 108) 124),(R (R Z6864 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z934,Z4203,Z7718,Z934⟩,⟨(R u29 Z1555 29),Z5106,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3451,Z7103,(R Z296 u72 72)⟩,⟨Z1142,Z4538,Z1142,Z1142⟩,⟨Z1763,Z5303,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6388,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3652,(R (R Z7382 u44 44) u108 108),Z500⟩,⟨Z1278,(R Z4771 u72 72),Z1278,Z1278⟩,⟨Z1962,Z5610,Z1962,Z1962⟩,⟨Z2764,Z6520,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3886,Z7611,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1409,Z1409⟩,⟨Z2133,(R (R Z5852 u62 62) u126 126),Z2133,Z2133⟩,⟨Z2877,Z6734,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3259,Z6911,(R u65 Z128 65)⟩,⟨(R u20 Z995 20),Z4322,Z7771,(R u20 Z995 20)⟩,⟨(R u93 Z1593 93),Z5143,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3500,(R (R Z7181 u44 44) u108 108),(R u103 Z346 103)⟩,⟨Z1175,Z4619,Z1175,Z1175⟩,⟨Z1819,Z5460,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z528,Z3719,Z7510,Z528⟩,⟨Z1329,(R Z4809 u72 72),Z1329,Z1329⟩,⟨(R u103 Z2008 103),Z5662,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2818,Z6556,Z2818,Z2818⟩⟩,⟨⟨Z722,(R Z4016 u72 72),Z7638,Z722⟩,⟨Z1442,Z4968,Z1442,Z1442⟩,⟨(R Z2186 u108 108),Z5982,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2893,Z6778,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2999,Z6819,(R u65 Z26 65)⟩,⟨(R u16 Z788 16),Z4084,(R (R Z7667 u44 44) u108 108),(R u16 Z788 16)⟩,⟨(R u93 Z1488 93),(R (R Z5019 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6026,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z200 1),Z3317,Z6977,(R u1 Z200 1)⟩,⟨(R u93 Z1070 93),Z4384,(R (R Z7821 u44 44) u108 108),(R u93 Z1070 93)⟩,⟨(R Z1658 u80 80),(R (R Z5192 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6242,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z372,Z3566,Z7253,Z372⟩,⟨Z1205,(R (R Z4732 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z560,Z3811,(R (R Z7551 u44 44) u108 108),Z560⟩,⟨Z1360,(R Z4838 u72 72),Z1360,Z1360⟩,⟨Z2044,(R (R Z5741 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2849,(R (R Z6632 u44 44) u108 108),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3080 124),Z6840,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4148,(R (R Z7690 u44 44) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5069,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z269,Z3375,(R (R Z7021 u44 44) u108 108),Z269⟩,⟨Z1124,Z4500,Z1124,Z1124⟩,⟨Z1749,Z5261,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z478,Z3619,Z7341,Z478⟩,⟨Z1221,(R Z4755 u72 72),Z1221,Z1221⟩,⟨Z1936,(R (R Z5586 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6492,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3854,Z7580,(R Z589 u44 44)⟩,⟨Z1393,(R Z4864 u72 72),Z1393,Z1393⟩,⟨Z2067,Z5785,Z2067,Z2067⟩,⟨Z2865,Z6672,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u109 (R u93 Z3147 93) 109),(R (R Z6868 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z979,Z4212,(R (R Z7741 u44 44) u108 108),Z979⟩,⟨(R u29 Z1565 29),Z5117,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6124,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3458,(R (R Z7111 u44 44) u108 108),Z300⟩,⟨Z1146,(R (R Z4548 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1788 u39 39),(R (R Z5312 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6400,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z504,Z3672,Z7492,Z504⟩,⟨(R u93 Z1292 93),(R Z4775 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R (R Z5641 u62 62) u126 126),Z1968,Z1968⟩,⟨(R Z2781 u126 126),Z6534,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3976 u72 72),(R (R Z7615 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,Z4910,Z1413,Z1413⟩,⟨Z2156,(R (R Z5864 u62 62) u126 126),Z2156,Z2156⟩,⟨Z2881,(R (R Z6741 u44 44) u108 108),Z2881,Z2881⟩⟩⟩,⟨⟨⟨Z141,Z3264,Z6947,Z141⟩,⟨(R u20 Z999 20),Z4334,(R (R Z7778 u44 44) u108 108),(R u20 Z999 20)⟩,⟨Z1606,Z5148,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6184,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z356,Z3512,Z7203,Z356⟩,⟨Z1183,Z4674,Z1183,Z1183⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z539,Z3737,Z7516,Z539⟩,⟨Z1341,(R Z4814 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2013 103),Z5675,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2822,(R (R Z6576 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z767,(R Z4036 u72 72),Z7642,Z767⟩,⟨(R u124 Z1449 124),(R (R Z4977 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2209,Z5990,Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 Z3026 124),Z6823,(R u65 Z30 65)⟩,⟨(R u16 Z792 16),(R (R Z4115 u62 62) u126 126),(R (R Z7672 u44 44) u108 108),(R u16 Z792 16)⟩,⟨(R u93 Z1492 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6034,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3321,Z6986,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z4415 u62 62) u126 126),(R (R Z7830 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5218,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z6258,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3577,(R (R Z7273 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1209,(R Z4737 u72 72),Z1209,Z1209⟩,⟨Z1867,Z5538,Z1867,Z1867⟩,⟨Z2628,(R (R Z6468 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z564,Z3817,Z7560,Z564⟩,⟨Z1375,(R Z4845 u72 72),Z1375,Z1375⟩,⟨Z2048,Z5746,Z2048,Z2048⟩,⟨Z2853,(R (R Z6640 u44 44) u108 108),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3087 124),Z6848,(R u65 Z66 65)⟩,⟨Z908,Z4172,Z7706,Z908⟩,⟨(R u93 Z1528 93),Z5090,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6078,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z282,Z3388,Z7082,Z282⟩,⟨Z1133,Z4515,Z1133,Z1133⟩,⟨Z1753,(R (R Z5266 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z489,Z3635,(R (R Z7346 u44 44) u108 108),Z489⟩,⟨Z1236,(R Z4759 u72 72),Z1236,Z1236⟩,⟨Z1945,(R (R Z5596 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z605,Z3868,Z7587,Z605⟩,⟨Z1400,(R Z4872 u72 72),Z1400,Z1400⟩,⟨(R Z2082 u72 72),(R (R Z5805 u62 62) u126 126),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2869,Z6714,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3216,Z6887,(R u1 Z104 1)⟩,⟨(R Z985 u84 84),(R (R Z4246 u62 62) u126 126),(R (R Z7748 u44 44) u108 108),(R Z985 u84 84)⟩,⟨(R u29 Z1569 29),Z5129,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z6132,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3465,Z7122,(R Z323 u39 39)⟩,⟨Z1155,(R (R Z4582 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u103 Z1797 103),Z5427,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6405,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z508,Z3689,Z7498,Z508⟩,⟨Z1309,(R (R (R Z4782 u62 62) u72 72) u126 126),Z1309,Z1309⟩,⟨Z1972,(R (R Z5648 u62 62) u126 126),Z1972,Z1972⟩,⟨(R Z2785 u126 126),(R (R Z6541 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z688,(R Z3984 u72 72),Z7622,Z688⟩,⟨(R u20 Z1418 20),(R (R Z4919 u62 62) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z2885,(R (R Z6757 u44 44) u108 108),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3284,Z6954,(R u20 Z161 20)⟩,⟨(R u20 Z1003 20),Z4350,(R (R Z7798 u44 44) u108 108),(R u20 Z1003 20)⟩,⟨Z1628,Z5160,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6194,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z360,Z3530,Z7216,Z360⟩,⟨Z1192,(R (R Z4688 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1834,(R (R Z5479 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z544,Z3761,(R (R Z7524 u44 44) u108 108),Z544⟩,⟨Z1345,(R Z4819 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2021 103),Z5697,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6586,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4048 u72 72),Z7646,(R Z774 u80 80)⟩,⟨(R u124 Z1458 124),Z4986,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2213 u44 44),Z5998,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2942,Z6805,Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38513 ok38513)
