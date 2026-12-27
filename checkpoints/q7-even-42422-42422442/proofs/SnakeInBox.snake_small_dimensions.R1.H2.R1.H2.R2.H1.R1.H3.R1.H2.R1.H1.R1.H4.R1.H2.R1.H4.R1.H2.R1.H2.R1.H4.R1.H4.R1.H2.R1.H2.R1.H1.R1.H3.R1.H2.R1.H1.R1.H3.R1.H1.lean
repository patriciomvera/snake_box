import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s36638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 107763951239216) (lf 57349)) (node (lf 1035927981531652230) (lf 109960827043856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 869299194305118384) (lf 7822284265248361283614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 9371900852629469298742) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3359023) (lf 8781325797102559870990) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 6715389545532692463640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128656552321162) (lf 139650057355316) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792233005) (lf 117661971955796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339658901) (lf 3342709) (lf 9445795912016963928112) (lf 99516339658901)) (node (lf 134702591025301) (lf 7895918118056491204636) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 8855247897879028072492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279994892218925104) (lf 1071941932861472780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269907) (lf 86871082516496) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 117659421818926) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 1130537662861443182) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 141304358772929) (lf 114362363281476) (lf 10000375941)) (node (lf 59926672416781) (lf 9298113855443775946768) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 116558836432926) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 7896125303430559924288) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3350935) (lf 8707800032884510294036) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 98966247473176) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510062301381) (lf 139650862661696) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 9372026969911710318676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650343447) (lf 3506557) (lf 8781695121958818873412) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 9298023798844391161900) (lf 7986667543) (lf 7986667543)) (node (lf 141303419314385) (lf 1153006726691160084) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 999886538786652302) (lf 117657408552976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7527136372163099492404) (lf 16980353229) (lf 16980353229)) (node (lf 17248985321) (lf 135249326424076) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 130855843250256) (lf 11208417415)) (node (lf 103915728511117) (lf 7822122132363240767512) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 9372080983420424912926) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8265105220901695832128) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 3457357) (lf 8707691955289546227748) (lf 44533509398541)) (node (lf 1080969475564880016) (lf 109961363914776) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53331750395921) (lf 1736788) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 11141341222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 6715299469142098378768) (lf 8781695128555888640080) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 95667980976156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272585) (lf 8855401020266358947884) (lf 6510272585) (lf 6510272585)) (node (lf 9224480056519836713138) (lf 1130531061630828592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509797401) (lf 6715398548333900709904) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808193998979228) (lf 138549069316126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587295) (lf 139650057355316) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 127553281785876) (lf 2072701) (lf 2072701)))) (node (node (node (lf 42334217805837) (lf 3178789) (lf 5534689831825006821388) (lf 42334217805837)) (node (lf 61026049777679) (lf 8855148807692109463576) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 1425454) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 139651399532616) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3211625) (lf 9445615768031868780592) (lf 12013723795)) (node (lf 29140480991253) (lf 9371900836136794882072) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 138553498501216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129856913489) (lf 15973179502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 6715317483540607893520) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 9297978754052024352796) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 9371765740242601426990) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 1130537660177088582) (lf 16980549813) (lf 16980549813))) (node (node (lf 98967590576260) (lf 7084369458605781860368) (lf 98967590576260) (lf 98967590576260)) (node (lf 12819292335) (lf 9371729702649489375262) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 8855301946572114755638) (lf 876645) (lf 876645)) (node (lf 70927023792239) (lf 140747555733526) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 129754184122416) (lf 1138821)) (node (lf 11745468587) (lf 112159850332176) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231119024) (lf 9298023791147809767454) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 9298167919530025418806) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3244337) (lf 7674638246268285353998) (lf 7527046286980976582794)) (node (lf 1450033) (lf 7822194189957278826520) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 123157516910646) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623227781164) (lf 123159664394326) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136316053) (lf 3252619) (lf 8707755016679445807160) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9371657643955939688476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 100067101294636) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 1130517865209397262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85837127663780156267462668) (lf 8855148803294062952464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 116558702215196) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 139649654702126) (lf 6241820749) (lf 6241820749)) (node (lf 16577781975) (lf 78074720927756) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 141304224686305) (lf 134153572876356) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 9298239956233342550032) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289221) (lf 138549069316126) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 9371864829330008408128) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206245908618) (lf 3522881) (lf 9445804903823055896596) (lf 783713206245908618)) (node (lf 132503030849709) (lf 7379517368183718068248) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960629957) (lf 117661166649416) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 9298240000213807661152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 3408255) (lf 9445795923012080205892) (lf 47832447049751)) (node (lf 135802505339063) (lf 6715389547731715719196) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 7822338316140471222316) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014928) (lf 1130534359360454692) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080612377) (lf 6420241635954756255760) (lf 2080612377) (lf 2080612377)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9371810779537410097204) (lf 1826911) (lf 1826911)) (node (lf 140753999134952) (lf 101164599672846) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1138699) (lf 3244303) (lf 130857453863016) (lf 1138699)) (node (lf 130303739076749) (lf 9297861658262689251352) (lf 130303739076749) (lf 130303739076749)) (node (lf 117661167575174) (lf 109962706092076) (lf 117661167575174) (lf 117661167575174)) (node (lf 9076870068535266164902) (lf 8855446067257749012544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559503) (lf 3211609) (lf 9445804913718660546598) (lf 114910844559503)) (node (lf 3557187603) (lf 9371846792941266337816) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192721) (lf 2064508) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 12349300792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782210711) (lf 83572547584016) (lf 8781713156148537688168) (lf 118209782210711)) (node (lf 31339772813337) (lf 9297942725255005323292) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256153) (lf 9298239971626505338924) (lf 6510256153) (lf 6510256153)) (node (lf 68727329169461) (lf 1153018270220419099) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362280977) (lf 7822203192758487072784) (lf 4362280977) (lf 4362280977)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 9371900851529957670964) (lf 794705) (lf 794705)) (node (lf 114852675792889672121417788) (lf 135249863294996) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 112709673787531) (lf 3309861) (lf 6789077436038792790028) (lf 112709673787531)) (node (lf 97318524510351) (lf 98966247473176) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 131953073193006) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 138552156323916) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 3244397) (lf 9076689893756261417008) (lf 29139004497941)) (node (lf 64324987297813) (lf 8855446045267516456984) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 139654889193596) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 16510050422) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 466969) (lf 85771570872336) (lf 466969) (lf 466969)) (node (lf 516157) (lf 105563585773596) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 7896071250339426730030) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 1130534362313244752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049348) (lf 8855256889685120040976) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 8855247890182446678046) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 7896107283534492270646) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 114360215797796) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 141304359002353) (lf 140749300564016) (lf 1204363)) (node (lf 15772016811) (lf 9371864802941729341456) (lf 15772016811) (lf 15772016811)) (node (lf 55531042086981) (lf 8855337962174994251806) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 109964048269376) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3359031) (lf 9445669792535699652622) (lf 25840603766799)) (node (lf 35737416622097) (lf 6641611576436974796824) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 109964048269376) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 131956428636256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 3449251) (lf 7674737355146901635140) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 100066027552796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 9371765739143089799212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363537) (lf 1130485979774369812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990878240020267148) (lf 95667175669776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 138548935098396) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 8855401021365870575662) (lf 8389369885) (lf 8389369885)) (node (lf 135805189939383) (lf 96766418878476) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617368583) (lf 17248952513) (lf 127556637229126) (lf 2617368583)) (node (lf 97318390292645) (lf 85772107743256) (lf 97318390292645) (lf 97318390292645)) (node (lf 954875284611965060) (lf 9371900839435329765406) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798631) (lf 131954281152576) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973581) (lf 3293509) (lf 9076590800270807924758) (lf 1140973581)) (node (lf 106114751766673) (lf 105563317338136) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 139651399532616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 10403037198) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 3539327) (lf 8707908146763358076998) (lf 118207768879251)) (node (lf 100617327796375) (lf 94568469331996) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 9371864818334892130348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445818463007429755056) (lf 1130531060959739942) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080579601) (lf 7379472327789397770256) (lf 2080579601) (lf 2080579601)) (node (lf 12953559197) (lf 100066161770526) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 7822338320538517733428) (lf 8523604055) (lf 8523604055)) (node (lf 140753999036600) (lf 130851414065166) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13624254603) (lf 3473693) (lf 134156257230956) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 6420178589958019465240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 9372026958916594040896) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 936845489248256140) (lf 3391835) (lf 8707691961886615994416) (lf 936845489248256140)) (node (lf 16308936883) (lf 9298077831044803428376) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 13288824902) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551489900690) (lf 8855121781696298680336) (lf 9445804952201567518828) (lf 7896026205551489900690)) (node (lf 1405158271937314840) (lf 7527082315773431414812) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1549291054011318296) (lf 7896017207143898185774) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 112434676543674628493180980) (lf 1153022670079524920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1351717) (lf 9371729694952907980816) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9371720695450234617886) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474257) (lf 9298239976024551850036) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104664527037) (lf 101165136543766) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 86321394720901) (lf 3260711) (lf 9445525676248111906828) (lf 86321394720901)) (node (lf 105015240155279) (lf 112160387203096) (lf 105015240155279) (lf 105015240155279)) (node (lf 114362699792580) (lf 105565196386356) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943819) (lf 9298113888429124780108) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 8781587024572645507120) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 86871887822876) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 95669054717996) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186161) (lf 698136016963354636) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101165338640532) (lf 9297861653864642740240) (lf 101165338640532) (lf 101165338640532)) (node (lf 516139) (lf 8855301932278463594524) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9371810776238875213870) (lf 1826971) (lf 1826971)) (node (lf 65428660084791) (lf 1130533264412213352) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1324114368627269638) (lf 7527136352371890192400) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4362543153) (lf 7527091324072197799966) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 9371864823832450269238) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 135250937036836) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 4630618117) (lf 17249067233) (lf 129754720993336) (lf 4630618117)) (node (lf 59926672416811) (lf 131951059927056) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953940565910847266820) (lf 7896125284738862252062) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 9298059838636526469184) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3277113) (lf 8707655917696434176020) (lf 87420906365063)) (node (lf 62126769446957) (lf 9371729699350954491928) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 117660629778496) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 139654889193596) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 8560226106682844512324) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 1277980) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 7822284272944942678060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057856689) (lf 1130531059751780372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 9298113862040845713436) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 9372026949020989390894) (lf 15101304989) (lf 15101304989)) (node (lf 16577896633) (lf 114358605185036) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 135253218738246) (lf 4765048839)) (node (lf 130303739125901) (lf 6715317487938654404632) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 8855446048566051340318) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8265096213702441074752) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957263) (lf 3260743) (lf 9445669796933746163734) (lf 5435957263)) (node (lf 864788446912544912) (lf 8855301930079440338968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 10403102742) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834823) (lf 83572547584016) (lf 9445795924111591833670) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 9371720694350722990108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 138550008840236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 1130537658029604902) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813777) (lf 8855211853688846254096) (lf 6509813777) (lf 6509813777)) (node (lf 16980091061) (lf 116558836432926) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 116560312827956) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 96766955749396) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155085) (lf 3408159) (lf 135255903092846) (lf 1155085)) (node (lf 26941189316623) (lf 86871619387416) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 139649520484396) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 9298077857433082495048) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675923) (lf 3195235) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 1089971177462849682) (lf 131951596797976) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085524113) (lf 131955757547606) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084202605) (lf 15570526312) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1253401) (lf 85771570872336) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 7527091322972686172188) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 7822239238048180518958) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 1071964473856475204) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773348927599370608644) (lf 98965710602256) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575607) (lf 7822203200455068467230) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 7527136373262611120182) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345000124) (lf 127553416003606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112710479126669) (lf 3391789) (lf 8707800028486463782924) (lf 112710479126669)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 116560312827956) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 9371909871923351961676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626131) (lf 3482023) (lf 8781695110963702595632) (lf 99516339626131)) (node (lf 103916265447589) (lf 7084261378811794538524) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 7084360466799689891884) (lf 7852433477) (lf 7852433477)) (node (lf 111225898279995991999184944) (lf 1130517865075179532) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 237595) (lf 6420178585559972954128) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 109961632350236) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 8855355985369596788782) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 1153059508886437992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100067236438150) (lf 8855301925681393827856) (lf 100067236438150) (lf 100067236438150)) (node (lf 96718788228421268288241712) (lf 9297978755151535980574) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 131953610063926) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841393) (lf 129753513033766) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 155655) (lf 70927023611969) (lf 108863462883376) (lf 155655)) (node (lf 1400875) (lf 7896107262643771342864) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545776) (lf 7896071241543333707806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 8855401025763917086774) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 3457327) (lf 9445408583757311688718) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 7084324427007554584600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 105565330604086) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 131955623329876) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108525703317) (lf 3162487) (lf 9445804919216218685488) (lf 117108525703317)) (node (lf 134702859460757) (lf 8264852999531353325596) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 9297969755648862617644) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 1130534357749841932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 7822131135164449013776) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 8855355975473992138780) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 123156980039726) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 1130538762373087342) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 17249050865) (lf 127556503011396) (lf 11074117765)) (node (lf 59926403915789) (lf 9371900831738748370960) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111478853765) (lf 117658348077086) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 8265060184905422045248) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3375425) (lf 8781713109969049321492) (lf 6420178585566483398790)) (node (lf 11216124826914795126800) (lf 7896017195049270280216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323589) (lf 112163608428616) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 9372081013107238862932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836387863) (lf 3539325) (lf 9445777908613570691140) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 138548935098396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 9371810775139363586092) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314353) (lf 1130500274499485732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 999903581552459926) (lf 131951059927056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 8855446047466539712540) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 105565196386356) (lf 14832738461) (lf 14832738461)) (node (lf 17248985273) (lf 82472901722126) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 135253889826896) (lf 13355901063)) (node (lf 130304812916909) (lf 7895909108658213191704) (lf 130304812916909) (lf 130304812916909)) (node (lf 118210990497927) (lf 95669054717996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 8855401031261475225664) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436219409) (lf 3490125) (lf 9445795905419894161444) (lf 5436219409)) (node (lf 1080969475564863632) (lf 7822320290746845429784) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843418129) (lf 1753174) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 16845684774) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145171) (lf 7084234350616960499728) (lf 8781713142954398154832) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 9298122878036193493036) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 1130533260654116912) (lf 2007157) (lf 2007157))) (node (node (lf 4362313745) (lf 7084333429808762830864) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 139648580960286) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7896161325630509187124) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 129752305074196) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 6493920523659648335884) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 9297870665461944008728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028805) (lf 116559910174766) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 116561923440716) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3228009) (lf 8560181059691454447664) (lf 14161207443)) (node (lf 64324987412517) (lf 8855401009271242670104) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823225868432) (lf 139653010145376) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856913457) (lf 16846274670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410069) (lf 7084252365015470014480) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 9371765730346996776988) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 7527136368864564609070) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 1153059506604736582) (lf 16443547861) (lf 16443547861))) (node (node (lf 125356406571173) (lf 7527091316375616405520) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819292319) (lf 7084360459103108497438) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9298023804341949300790) (lf 942181) (lf 942181)) (node (lf 115457138711704186634747966) (lf 96768029491236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 130853695766576) (lf 1204357)) (node (lf 11611234443) (lf 7822338300747308433424) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620096901296) (lf 9371810767442782191646) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 9298239977124063477814) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 8707655914397899292686) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 7895981166252251250712) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 131955757547606) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 3277175) (lf 8707800052675719594040) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 7896026213243641315372) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 1130533258372415502) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103914386137229) (lf 9297870661063897497616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466523) (lf 117658213859356) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 7896161322331974303790) (lf 8389369941) (lf 8389369941)) (node (lf 16577781943) (lf 81373255860236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 141304224686273) (lf 135253084520516) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 9372026932528314974224) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840311429) (lf 139648580960286) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 116561118134336) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908614) (lf 3547567) (lf 9076897043945958047764) (lf 783713206245908614)) (node (lf 106114751783057) (lf 100065759117336) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9372081028500401651824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 9445804930211334963268) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 7084324429206577840156) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7896125292435443646508) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014896) (lf 1130537657895387172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080612369) (lf 6641602564839673528336) (lf 2080612369) (lf 2080612369)) (node (lf 8389107741) (lf 94568603549726) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 7527172400960118521908) (lf 6510338135) (lf 6510338135)) (node (lf 1153056760913526968) (lf 107761669537806) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1006739467) (lf 3195157) (lf 135255500439656) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9371648634557661675544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126457260597382) (lf 112161729380396) (lf 126457260597382) (lf 126457260597382)) (node (lf 1908841) (lf 9298167925027583557696) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 3277145) (lf 7231952435987167510576) (lf 114910844559501)) (node (lf 7717953587) (lf 112160387203096) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 2080894) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017710) (lf 16845832248) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 7822104113566684741648) (lf 9445795942803289505896) (lf 118209782145159)) (node (lf 35737953558553) (lf 9371729701549977747484) (lf 35737953558553) (lf 35737953558553)) (node (lf 5704851481) (lf 9372026947921477763116) (lf 5704851481) (lf 5704851481)) (node (lf 13724936101522781798484) (lf 1130531062167699512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6509764625) (lf 8264925050528321617936) (lf 6509764625) (lf 6509764625)) (node (lf 8523358271) (lf 7822194193255813709854) (lf 8523358271) (lf 8523358271)) (node (lf 1056865) (lf 8855401024664405458996) (lf 1056865) (lf 1056865)) (node (lf 114852565098911132447113276) (lf 140747421515796) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 95118293049483) (lf 3326245) (lf 8707538819708075819020) (lf 95118293049483)) (node (lf 131403519221931) (lf 100065759117336) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035271) (lf 138550143057966) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 139651667968076) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3260781) (lf 9445624775231123537968) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9298239960631389061144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 6715398563727063498796) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 16846340214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462613) (lf 7822122127965194256400) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 7822284264148849655836) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 8265006131814288850990) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 1130537660848177232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368103) (lf 9297978747454954586128) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 9297969747952281223198) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 112162400469046) (lf 1925349) (lf 1925349)) (node (lf 141304358953199) (lf 129753378816036) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 80273610948740) (lf 141304359002337) (lf 107764488110136) (lf 80273610948740)) (node (lf 15771984011) (lf 116557896908816) (lf 15771984011) (lf 15771984011)) (node (lf 46734412128261) (lf 9298059819944828796958) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 7822320312737077985344) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3408183) (lf 9445804900524521013262) (lf 9961448974183116652550)) (node (lf 62126769446959) (lf 7084333434206809341976) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827885064449117683724) (lf 112163071557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 138553498501216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 8560181070686570725444) (lf 6641530511650192507012)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 7379562415175108132908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507191877809) (lf 1130494775867523092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282651873428) (lf 98965710602256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 139648446742556) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 9298122879135705120814) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 101164465455116) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 17248821441) (lf 129755660517446) (lf 4764852231)) (node (lf 97318390292621) (lf 6346382606463792283672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026932878649892996) (lf 8855401012569777553438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6912794663) (lf 138551351017536) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 3342661) (lf 8707691947592964833302) (lf 26939175854093)) (node (lf 132504104607917) (lf 7822284261949826400280) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 1671244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 16845488142) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 3244417) (lf 8781695123058330501190) (lf 87421443301511)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 116559775957036) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913395) (lf 1062940778772611099) (lf 7986913395) (lf 7986913395))) (node (node (lf 4362330137) (lf 7527046280379342618640) (lf 4362330137) (lf 4362330137)) (node (lf 16980123837) (lf 105563719991326) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 8855355988668131672116) (lf 6376054815) (lf 6376054815)) (node (lf 140753864818872) (lf 134149948997646) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 11476787339) (lf 3490077) (lf 135255768875116) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 6641539518842936737816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 123156845821996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 9372081002112122585152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936845489248256140) (lf 3318163) (lf 8781478938181588418608) (lf 936845489248256140)) (node (lf 12282388627) (lf 116558433779736) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 138552693194836) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983726) (lf 16845946950) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026202252887867526) (lf 9297843639466133225488) (lf 9445831973799331790956) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 9371756733043346669614) (lf 761931) (lf 761931)) (node (lf 13724936101521842143284) (lf 1130517868833275972) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1315106070263595045) (lf 6715425569931664982032) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 9372026952319524274228) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664395965) (lf 107762206408726) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 95117487743109) (lf 3309863) (lf 7231952416195958210572) (lf 95117487743109)) (node (lf 131404458762415) (lf 1245208) (lf 131404458762415) (lf 131404458762415)) (node (lf 127556839325892) (lf 109963242962996) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 9371900864724097204300) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 3375473) (lf 9002947953457562779696) (lf 86321931657363)) (node (lf 101716973740181) (lf 6346391615862070296604) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 7895990184446622285868) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 738675560435449868) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165338640532) (lf 9371648630159615164432) (lf 101165338640532) (lf 101165338640532)) (node (lf 417835) (lf 9298023790048298139676) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 109962840309806) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1324114369164140550) (lf 105562780467216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 70922862534705) (lf 100066161770526) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 116560447045686) (lf 1990891) (lf 1990891)) (node (lf 9445881521099197104318) (lf 140748495257636) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 2483200005) (lf 17249067201) (lf 130854232637496) (lf 2483200005)) (node (lf 24741897609229) (lf 138548129792016) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940565911115702276) (lf 8855355976573503766558) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547813) (lf 9371846814931498893376) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3359035) (lf 8781442893991406600212) (lf 96216999387271)) (node (lf 62125695672337) (lf 7084360455804573614104) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082829) (lf 123158187999296) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 9298122900026426048596) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 8707800059272789360708) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 116558702215196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 7896071249239915102252) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 1071941933398343700) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563215) (lf 112159850332176) (lf 2080563215) (lf 2080563215)) (node (lf 4362575917) (lf 9371900838335818137628) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 9372080992216517935150) (lf 14832804045) (lf 14832804045)) (node (lf 17249001705) (lf 127552744914956) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 140750776959046) (lf 10134610055)) (node (lf 103915728511141) (lf 7084252369413516525592) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468229559387750471) (lf 9298167906335885885470) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257831) (lf 8855392024062220468288) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398543) (lf 3293511) (lf 9445795897723312766998) (lf 44533509398543)) (node (lf 1080969475564880044) (lf 9298023787849274884120) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 131955086458956) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 16845553686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118207768879239) (lf 6346364587667236257808) (lf 9445804931310846591046) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 6715398554930970476572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 139649520484396) (lf 6510272597) (lf 6510272597)) (node (lf 16577880275) (lf 1130538757541249062) (lf 16577880275) (lf 16577880275))) (node (node (lf 6510092319) (lf 9297933711458680799248) (lf 6510092319) (lf 6510092319)) (node (lf 12684992669) (lf 117658348077086) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 117659824472116) (lf 15101321375) (lf 15101321375)) (node (lf 2089211) (lf 101165002326036) (lf 2089211) (lf 2089211)))) (node (node (node (lf 24740957921293) (lf 3440927) (lf 140753461313646) (lf 24740957921293)) (node (lf 61026184060967) (lf 7822131139562495524888) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 105564793733166) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 116561655005256) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3228003) (lf 8560172052492199690288) (lf 10134659219)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 138552827412566) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 16846225512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910037) (lf 6346382602065745772560) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 100066027552796) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 7896026214343152943150) (lf 1007691) (lf 1007691)) (node (lf 139104664576181) (lf 1130534361507938372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668560) (lf 105565330604086) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445872513899808129212) (lf 129752439291926) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 112711552868493) (lf 3440941) (lf 9445669791436188024844) (lf 112711552868493)) (node (lf 131404458745999) (lf 131951596797976) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 117659824472116) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 9298239989218691383372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670547) (lf 3178869) (lf 9076843016143592292400) (lf 117108525670547)) (node (lf 103916265447573) (lf 7526983236581629083676) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 7379508371979579588652) (lf 5704818709) (lf 5704818709)) (node (lf 111225344864161882050265136) (lf 1130531059214909452) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 253979) (lf 6641539514444890226704) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7822320292945868685340) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9298077843139431333934) (lf 1663131) (lf 1663131)) (node (lf 13798732086115580952630) (lf 1130534364192292972) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 126456052433063) (lf 9298023783451228373008) (lf 126456052433063) (lf 126456052433063)) (node (lf 106115691389105) (lf 9371765731446508404766) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 138550679928886) (lf 7852597349) (lf 7852597349)) (node (lf 70927023841377) (lf 135251071254566) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 70926889525345) (lf 114361021104176) (lf 1161938600137375748)) (node (lf 3154485291) (lf 9298059812248247402512) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 9298122883533751631926) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3178801) (lf 9445480641351349747726) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 7379472332187444281368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710789) (lf 112162400469046) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 138552693194836) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190661) (lf 3211639) (lf 7674728341350577111096) (lf 99516071190661)) (node (lf 134702322458773) (lf 8855148809891132719132) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 7084369473998944649260) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 738675560569667598) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 7895918111459421437968) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 9298077833243826683932) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 131953073193006) (lf 8389402717) (lf 8389402717)) (node (lf 17114783959) (lf 1153052355081388059) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 17249050849) (lf 129755526299716) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 8855401004873196158992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125907571875973) (lf 123155906297886) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 8855355995265201438784) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 3408193) (lf 9003074038853966594068) (lf 711647915559436422)) (node (lf 106114751783085) (lf 8855247886883911794712) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1638472) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 9298239994716249522262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 3359103) (lf 8781713136357328388164) (lf 47832447000599)) (node (lf 101717107957911) (lf 139648446742556) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 7527172396562072010796) (lf 135804116164807) (lf 135804116164807)) (node (lf 132506789224625) (lf 1062939682415673380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999903581552459918) (lf 138548129792016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 9298239962830412316700) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 8855301945472603127860) (lf 16980353181) (lf 16980353181)) (node (lf 16443580601) (lf 91268994875406) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 140751448047696) (lf 13356032135)) (node (lf 130304007577741) (lf 8264843990133075312664) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007083520135) (lf 98967589650476) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 9298122889031309770816) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 3391829) (lf 6789194543922755797030) (lf 97316511015053)) (node (lf 1466419) (lf 8855337958876459368472) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1835104) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 11812429872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 7379382255796850196496) (lf 9445795929609149972560) (lf 100615985488007)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 5839069209) (lf 9371909854331165917228) (lf 5839069209) (lf 5839069209)) (node (lf 68727329415221) (lf 1130534360165761072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6509797393) (lf 7527055287578597376016) (lf 6509797393) (lf 6509797393)) (node (lf 4362592311) (lf 6641602572536254922782) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 8855392017465150701620) (lf 794717) (lf 794717)) (node (lf 114852675792889672658419772) (lf 130851816718356) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 86321394720907) (lf 3227941) (lf 7674512144379207122956) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 9371657641756916432920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047094345) (lf 117659421818926) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 117661435084876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 8707755012281399296048) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9298122867041077215256) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653840) (lf 138554572243056) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 70926084202545) (lf 16375832692) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 204821) (lf 7379400270195359711248) (lf 204821) (lf 204821)) (node (lf 12953526425) (lf 7379562406379015110684) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 105564793733166) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 1130531063778312272) (lf 16443547829) (lf 16443547829))) (node (node (lf 125355869642884) (lf 100065222246416) (lf 125355869642884) (lf 125355869642884)) (node (lf 17114325175) (lf 7527082316872943042590) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 9371810780636921724982) (lf 942183) (lf 942183)) (node (lf 115457138711704186634616894) (lf 107763145932836) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138823) (lf 14167680482238421270592) (lf 134152230699056) (lf 1138823)) (node (lf 15772000427) (lf 8855355968876922372112) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 7527172388865490616350) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 9372026953419035902006) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3424565) (lf 8781442890692871716878) (lf 7527046286980976582788)) (node (lf 26941189365777) (lf 8855211858086892765208) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388872717) (lf 138550679928886) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 138552827412566) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525670533) (lf 3309943) (lf 9445795916415010439224) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 95667980976156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 8855256905078282829868) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 1071941932995690510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 9371657637358869921808) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056371) (lf 123155772080156) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 9298113871936450363438) (lf 6241820701) (lf 6241820701)) (node (lf 16577650871) (lf 82472767504396) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 882795696851353733) (lf 141304224555201) (lf 140750642741316) (lf 882795696851353733)) (node (lf 90673421238057828838834188) (lf 9372080975723843518480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125908377182341) (lf 8855392005370522796062) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 117660629778496) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3195205) (lf 7305703369191469744150) (lf 783713206178758790)) (node (lf 132504104607919) (lf 7896026202248525037592) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132676) (lf 131954818023496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 10403020812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301523) (lf 3473791) (lf 8560226107782356140102) (lf 87421443301523)) (node (lf 135802102669479) (lf 7379472334386467536924) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8265060173910305767468) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 1130500274633703462) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4362330141) (lf 6715389541134645952528) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 95668115193886) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 7822320306140008218676) (lf 8523620447) (lf 8523620447)) (node (lf 140753999134904) (lf 114358739402766) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 9597722763) (lf 3277079) (lf 140753058660456) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 86871619387416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789254) (lf 1409068) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282160193960349040712) (lf 9371954901322555981888) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96766755192972) (lf 3293529) (lf 7305739412282139934768) (lf 96766755192972)) (node (lf 12282405043) (lf 7822338305145354944536) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 117661971955796) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796782) (lf 13154607172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6715326495144419672198) (lf 7895891089861657165840) (lf 9445804950002544263272) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 7084360458003596869660) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510157849) (lf 9372080991117006307372) (lf 6510157849) (lf 6510157849)) (node (lf 13724936101522781667380) (lf 1130533261190987832) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6510092313) (lf 8855220860888101011472) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 8855211861385427648542) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 9298122882434240004148) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719085) (lf 91269531746326) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 112710479093899) (lf 3162407) (lf 6789140486433576091660) (lf 112710479093899)) (node (lf 97318524477583) (lf 105563317338136) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 139649654702126) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 7896161338824648720460) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 3162479) (lf 8560226095687728234544) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 9372026936926361485336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 7379481350381815316524) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 17181139072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101165338640532) (lf 8264843985735028801552) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 7896071240443822080028) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 8855301942174068244526) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 1130538760359821392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 56628540203047) (lf 9371765723749927010320) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371810785588483047582) (lf 9371756724247253647390) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 7896125297933001785398) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106334) (lf 130852890460196) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1089541) (lf 141304359002305) (lf 108863999754296) (lf 1089541)) (node (lf 1053937981860438154) (lf 117657408552976) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 11953940565911115726917) (lf 112160789856286) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676933) (lf 7896107289032050409536) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3424567) (lf 6493992585651732906004) (lf 87420906365067)) (node (lf 62125695688721) (lf 95667712540696) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827939109294114947084) (lf 1572928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 138554572243056) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 8707755023276515573828) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 109961632350236) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 7527136367765052981292) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 1130512368053829652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 990895282651873420) (lf 100065222246416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 7896161312436369653788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 9371909855430677545006) (lf 15101305037) (lf 15101305037)) (node (lf 17249001717) (lf 107761535320076) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617434119) (lf 141303419248833) (lf 130855172161606) (lf 2617434119)) (node (lf 130304007577771) (lf 6420169582758764707864) (lf 130304007577771) (lf 130304007577771)) (node (lf 1026937276696404100) (lf 9298122870339612098590) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040927463) (lf 139650862661696) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3162439) (lf 9445561710542689075222) (lf 44531361898509)) (node (lf 132503030833297) (lf 7896071238244798824472) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 10403086356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985504407) (lf 5756068777307456864272) (lf 9445777909713082318918) (lf 100615985504407)) (node (lf 105015642742935) (lf 8855211860285916020764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 117659287601196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813785) (lf 94567664025616) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 112160789856286) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 9298077846437966217268) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 82473304375316) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13624270987) (lf 3522845) (lf 140753327095916) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7084261376612771282968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 131952938975276) (lf 4899528773) (lf 4899528773)) (node (lf 1621357445551800392) (lf 112163608428616) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 114361021636750) (lf 3514795) (lf 9445561724836340236336) (lf 114361021636750)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 139652204838996) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 13959913552) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551489900678) (lf 9371630615761105649680) (lf 9445831974898843418734) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 9371756723147742019612) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 7084369475098456277038) (lf 761883) (lf 761883)) (node (lf 16980549875) (lf 1130531062973005892) (lf 16980549875) (lf 16980549875))) (node (node (lf 1315106069726666756) (lf 7084360451406527102992) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8523341871) (lf 7527055295275178770462) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 9372080995515052818484) (lf 123709958095056) (lf 123709958095056)) (node (lf 9445872513900345131228) (lf 108861718052886) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 112709673787525) (lf 3326247) (lf 7674674273965792755724) (lf 112709673787525)) (node (lf 131403519221903) (lf 116558433779736) (lf 131403519221903) (lf 131403519221903)) (node (lf 127557309112518) (lf 112162266251316) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224444023324234301610) (lf 8855401037858544992332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 3408241) (lf 9445669811227397324848) (lf 99516071190675)) (node (lf 99517816152213) (lf 6420178592157042720796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771796639890) (lf 8855220876281263800364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084153393) (lf 1130493675819008012) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12349284502) (lf 86871082516496) (lf 12349284502) (lf 12349284502)) (node (lf 94905178124558540946620442) (lf 9371810766343270563868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 112161863598126) (lf 2056403) (lf 2056403)) (node (lf 13798732086116386390102) (lf 1130537662458789992) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100617059360903) (lf 7822284257551779889168) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575993) (lf 7822239229252087496734) (lf 8657575993) (lf 8657575993)) (node (lf 133056612319460) (lf 117659958689846) (lf 133056612319460) (lf 133056612319460)) (node (lf 9408965512754617893054) (lf 96768163708966) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 4630683653) (lf 141304358904033) (lf 140749837434936) (lf 4630683653)) (node (lf 26941055082509) (lf 139647641436176) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 112163071557696) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3391803) (lf 9445561709443177447444) (lf 96217938927759)) (node (lf 62126769446929) (lf 7379508360984463310872) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871749) (lf 131954281152576) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 9371909876321398472788) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 9445669822222513602628) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 8265006130714777223212) (lf 7986667591) (lf 7986667591)) (node (lf 141303419347121) (lf 1130534358286712852) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 86441664369572064459407374) (lf 1179664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 8855401011470265925660) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 100067638165556) (lf 16980353237) (lf 16980353237)) (node (lf 17249001657) (lf 129751768203276) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 127557308317776) (lf 11208351879)) (node (lf 97318390243469) (lf 7379400274593406222360) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468229558448218118) (lf 9298239963929923944478) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577847527) (lf 9298113881832055013440) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473613) (lf 3342663) (lf 6789194542823244169252) (lf 3288473613)) (node (lf 1080961229026328720) (lf 9371810764144247308312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 44535388905489) (lf 138552156323916) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 11007123492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 6420151563962208682000) (lf 9445840960107865620550) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167561) (lf 7896161321232462676012) (lf 5839167561) (lf 5839167561)) (node (lf 16577880243) (lf 1130504673351368752) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946361873) (lf 9371720687753653223440) (lf 1946361873) (lf 1946361873)) (node (lf 16980091053) (lf 123155906297886) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 131953475846196) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 107762072190996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 42333143965709) (lf 3473695) (lf 140753863966836) (lf 42333143965709)) (node (lf 61026184060943) (lf 7895918115857467949080) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028807) (lf 109962840309806) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 123158724870216) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3309923) (lf 8707746005082144538672) (lf 12013707411)) (node (lf 31339638579237) (lf 139648178307096) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 139652339056726) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 15838961772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410071) (lf 6420169578360718196752) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 7822239228152575868956) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 8855256906177794457646) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 1130517868967493702) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229502117) (lf 8855247882485865283600) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 8855220868584682405918) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652176) (lf 7822284278442500816950) (lf 140752589652176) (lf 140752589652176)) (node (lf 9335178535360133824700) (lf 130851950936086) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 95118293049477) (lf 3457325) (lf 8781713105571002810380) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 138548666662936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 9372026965513663807564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283283) (lf 3195253) (lf 9445777897618454413360) (lf 117110136283283)) (node (lf 101716973625493) (lf 86871887822876) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433429) (lf 7527082324569524437036) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991998988336) (lf 1062934733606715404) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1286299) (lf 7084261372214724771856) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 9371846795140289593372) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 9371864819434403758126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783987) (lf 1130537662727225452) (lf 17114783987) (lf 17114783987))) (node (node (lf 126455515504774) (lf 9371810759746200797200) (lf 126455515504774) (lf 126455515504774)) (node (lf 141300197744825) (lf 7527136360068471586846) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 139650191573046) (lf 7047258181) (lf 7047258181)) (node (lf 70927023841345) (lf 140748629475366) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 1106053) (lf 70926889525313) (lf 127555160834096) (lf 1106053)) (node (lf 7181033515) (lf 9371846788543219826704) (lf 7181033515) (lf 7181033515)) (node (lf 1153027620231151792) (lf 8855301933377975222302) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 9371909859828724056118) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3211569) (lf 6789194530728616263694) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 94568200896536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 1490998) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630434348) (lf 139652204838996) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108257235077) (lf 3228023) (lf 8707746009480191049784) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 9297870667660967264284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 7527091331768779194412) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 747682759824424974) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329101) (lf 8264852992934283558928) (lf 1946329101) (lf 1946329101)) (node (lf 2056383) (lf 9371864809538799108124) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 138550143057966) (lf 6510321693) (lf 6510321693)) (node (lf 17114783927) (lf 1153059509825962102) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 17249050817) (lf 130855037943876) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 9298167898639304491024) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 131951999451166) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 9298077853035035983936) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 3473729) (lf 9445795896623801139220) (lf 783705509597364358)) (node (lf 97318524526737) (lf 7084369463003828371480) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 116561655005256) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 9372026971011221946454) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47830836371463) (lf 3383707) (lf 9003074065242245660740) (lf 47830836371463)) (node (lf 135802102669491) (lf 6420241642551826022428) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 112161729380396) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419117745) (lf 1130533259848810532) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8191210140077751713934) (lf 139647641436176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 9372026939125384740892) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 9298023803242437673012) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17248886969) (lf 96766553096206) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 891803995751956615) (lf 3244301) (lf 129757942218856) (lf 891803995751956615)) (node (lf 130304812884133) (lf 8855139800492854706200) (lf 130304812884133) (lf 130304812884133)) (node (lf 126458200129735) (lf 105564659515436) (lf 126458200129735) (lf 126458200129735)) (node (lf 15503777959) (lf 9371909865326282195008) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3424597) (lf 9445525690541763067942) (lf 114908697059469)) (node (lf 3691421747) (lf 9298059816646293913624) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 1966192) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452463) (lf 16845766704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 7526956208386795044880) (lf 9445804936808404729936) (lf 118208171532423)) (node (lf 35737953558581) (lf 8855220867485170778140) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 9298167914032467279916) (lf 6510256201) (lf 6510256201)) (node (lf 68727329300533) (lf 1130537658700693552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6510092317) (lf 95667175669776) (lf 6510092317) (lf 6510092317)) (node (lf 4362592303) (lf 7527046288075924013086) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 9298113875234985246772) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 134150351650836) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 95117487743115) (lf 3260709) (lf 8707529812508821061644) (lf 95117487743115)) (node (lf 97318524510375) (lf 94568200896536) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 123156980039726) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 131955086458956) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3195245) (lf 8781541988576371720240) (lf 1220629)) (node (lf 64325255864357) (lf 9371909843336049639448) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898621072) (lf 139654083887216) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856716849) (lf 16846323828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825410069) (lf 7526974222785304559632) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 7822284274044454305838) (lf 2056413) (lf 2056413)) (node (lf 16443416757) (lf 1130533262801600592) (lf 16443416757) (lf 16443416757))) (node (node (lf 125356406513796) (lf 7822239221555506102288) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 1594336947366314084) (lf 109963377180726) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 115457138711704186097745982) (lf 108862657576996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1204359) (lf 17249067261) (lf 135251742343216) (lf 1204359)) (node (lf 11745452171) (lf 9298077826646756917264) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 109961766567966) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9372080996614564446262) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3473717) (lf 9445525677347623534606) (lf 1171471)) (node (lf 62125695688749) (lf 9371720692151699734552) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 139652339056726) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136348821) (lf 3342711) (lf 9445804923614265196600) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 98966515908636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 9297978762848117375020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074417) (lf 1130534357884059662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 846763051944411276) (lf 94567664025616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 131951865233436) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 9371900848231422787630) (lf 8389369933) (lf 8389369933)) (node (lf 135805995245751) (lf 91268860657676) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 17248952545) (lf 114362497499206) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 5829873772398985314328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026937276964864197) (lf 9298113863140357341214) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798663) (lf 123158187999296) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 3260741) (lf 8707655918795945803798) (lf 1187857)) (node (lf 132503030849681) (lf 8855256894083166552088) (lf 132503030849681) (lf 132503030849681)) (node (lf 8117504253868195217548) (lf 138551887888456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 16845471756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 3506559) (lf 9445669823322025230406) (lf 100615582834835)) (node (lf 135802102669463) (lf 7527046286976412385308) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 9298077842039919706156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464106941382832) (lf 1130517866820010022) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6509813789) (lf 7084324422609508073488) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 112162266251316) (lf 6510338079) (lf 6510338079)) (node (lf 135256306679992) (lf 129751902421006) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11476770955) (lf 3391773) (lf 130857722298476) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 6346391613663047041048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 126458200121478) (lf 116559775957036) (lf 126458200121478) (lf 126458200121478)) (node (lf 1621357445551800420) (lf 9298239982621621616704) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114358941237388) (lf 3359067) (lf 7674674293757002055728) (lf 114358941237388)) (node (lf 12148170899) (lf 8855355973274968883224) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 123159530176596) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374702) (lf 16845930564) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7895918115861830975622) (lf 8264825971336519286800) (lf 9003083094431732973676) (lf 7895918115861830975622)) (node (lf 1405154423445291032) (lf 7379508363183486566428) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1549285556453179416) (lf 98967723868206) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 13724904574675183108148) (lf 1130534360702631992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6510092305) (lf 9297942718657935556624) (lf 6510092305) (lf 6510092305)) (node (lf 4228309023) (lf 9297933719155262193694) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 9371909858729212428340) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224653533) (lf 96767089967126) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 112711552835723) (lf 3227943) (lf 6789194529629104635916) (lf 112711552835723)) (node (lf 131403519221927) (lf 109961363914776) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 100067638165556) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 8855392030659290234956) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3285391) (lf 8707800048277673082928) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9372080980121890029592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 7527055302971760164908) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 17181925504) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268885140) (lf 8855139796094808195088) (lf 10268885140) (lf 10268885140)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 9298023799943902789678) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 1153035862406725659) (lf 2023543) (lf 2023543))) (node (node (lf 1324114369164197927) (lf 7379562399781945344016) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9298077847537477845046) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106302) (lf 134151425392676) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 2483134469) (lf 17249067249) (lf 114361557975096) (lf 2483134469)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (node (lf 11953940561512800755716) (lf 7822338308443889827870) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 8855337980866691924032) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 3178809) (lf 9002758786880050085908) (lf 96216999387275)) (node (lf 35737416605713) (lf 7895990173451506008088) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 139654083887216) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 9445624786226239815748) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 112160655638556) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 105564659515436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1130517865612050452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 8855392004271011168284) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 9298239972726016966702) (lf 16980386013) (lf 16980386013)) (node (lf 16577896681) (lf 108861046964236) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764917767) (lf 9482770506746634698944) (lf 134153707094086) (lf 4764917767)) (node (lf 130303739125925) (lf 6641530511643681980440) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276964839556) (lf 9371909846634584522782) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577798375) (lf 7896161332227578953792) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473615) (lf 3227975) (lf 9445624760937472376854) (lf 3288473615)) (node (lf 132504104607889) (lf 8265006119719660945432) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898083468) (lf 117661435084876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 16845537300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171548823) (lf 5829855753602429288464) (lf 8781713137456840015942) (lf 118208171548823)) (node (lf 135801968320663) (lf 9297933718055750565916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 131952938975276) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 4362330129) (lf 7822194185559232315408) (lf 4362330129) (lf 4362330129)) (node (lf 12685058205) (lf 1294366) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 9371864822732938641460) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 90169885884436) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7453250302387237781643) (lf 3359007) (lf 134156391448686) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7526983234382605828120) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 138550008840236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551784008) (lf 7822338331533634011208) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 114361021636748) (lf 3162467) (lf 7305793455477668479024) (lf 114361021636748)) (node (lf 16308920467) (lf 123155503644696) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 123159664394326) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 16846028880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551422750854) (lf 5829873768000938803216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 100067235512366) (lf 778315) (lf 778315)) (node (lf 16443662549) (lf 1130533261996294212) (lf 16443662549) (lf 16443662549))) (node (node (lf 1315106070263537668) (lf 7527082309176361648144) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8523341855) (lf 95668115193886) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 7379562420672666271798) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131196) (lf 114359276273686) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 95118293082253) (lf 3375405) (lf 8707691942095406694412) (lf 95118293082253)) (node (lf 131403384971407) (lf 117657945423896) (lf 131403384971407) (lf 131403384971407)) (node (lf 127557309112516) (lf 1474612) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 9298122895628379537484) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3457393) (lf 8707908134668730171440) (lf 117108257235091)) (node (lf 134702322573461) (lf 6641539521041959993372) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 9371729710346070769708) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1130500272888872972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12349284500) (lf 6346391609265000529936) (lf 12349284500) (lf 12349284500)) (node (lf 1564861) (lf 7527172387765978988572) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 7896125293534955274286) (lf 1728667) (lf 1728667)) (node (lf 13798732086116386258998) (lf 1130538761970434152) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 127005875364007) (lf 8265006115321614434320) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575985) (lf 8855256897381701435422) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 123157516910646) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 108862791794726) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 4630814725) (lf 141304358904001) (lf 108864805060676) (lf 4630814725)) (node (lf 59926672416805) (lf 8855391997673941401616) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 9371864810638310735902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7822338327135587500096) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3522875) (lf 7674728321559367811092) (lf 96217938911371)) (node (lf 11215908654132681342992) (lf 7527082313574408159256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871693) (lf 138551351017536) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 9298239993616737894484) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 3473789) (lf 8707908145663846449220) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 123155772080156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839052823) (lf 8855301941074556616748) (lf 5839052823) (lf 5839052823)) (node (lf 132507057660081) (lf 1130538756333289492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 855771350710796430) (lf 116557896908816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 9298122869240100470812) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 8855256909476329340980) (lf 14832803997) (lf 14832803997)) (node (lf 16577798329) (lf 130851279847436) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 129756331606096) (lf 13355835527)) (node (lf 130304007577765) (lf 85772107743256) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504451858438) (lf 9372026940224896368670) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 9371900858127027437632) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957261) (lf 3391821) (lf 9445525689442251440164) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 7527172385566955733016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 16845668388) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 6641512492847125954576) (lf 8707908152260916215888) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167513) (lf 8855392013067104190508) (lf 5839167513) (lf 5839167513)) (node (lf 16309182643) (lf 1130517867491098672) (lf 16309182643) (lf 16309182643))) (node (node (lf 4362313753) (lf 6641611572038928285712) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 131951999451166) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 138550545711156) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 114359142055956) (lf 2056427) (lf 2056427)))) (node (node (node (lf 42334217707533) (lf 3490079) (lf 140753998184566) (lf 42334217707533)) (node (lf 61026049810471) (lf 8264852997332330070040) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416069) (lf 112161863598126) (lf 5436416069) (lf 5436416069)) (node (lf 16175145189) (lf 131954818023496) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161191059) (lf 3178857) (lf 8781532981377116962864) (lf 14161191059)) (node (lf 64325255864371) (lf 8855392002071987912728) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898653896) (lf 131956428636256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202601) (lf 16846258284) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 204823) (lf 6641530507245635469328) (lf 204823) (lf 204823)) (node (lf 106115288703129) (lf 7896026204447548293148) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 9297978763947629002798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 1130534361642156102) (lf 16980549845) (lf 16980549845))) (node (node (lf 125905692565637) (lf 9297969740255699828752) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 9297942726354516951070) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 7896071254737473241142) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 135249997512726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112710479093893) (lf 3506477) (lf 9445795892225754628108) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 131953475846196) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 9372081008709192351820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657349) (lf 3277173) (lf 8781713125362212110384) (lf 86321931657349)) (node (lf 134702591025317) (lf 7822131141761518780444) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 98967589650476) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 1130533258238197772) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 112160655638556) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 116559910174766) (lf 1810525) (lf 1810525)) (node (lf 16577880279) (lf 1153059509154873452) (lf 16577880279) (lf 16577880279))) (node (node (lf 126456052375686) (lf 7527172381168909221904) (lf 126456052375686) (lf 126456052375686)) (node (lf 141300197695665) (lf 105563719991326) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 7896161326730020814902) (lf 7047258149) (lf 7047258149)) (node (lf 70927023743073) (lf 101166881374256) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p36638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1606d8112a587135c95751878b261752358c01100da461a356c6b10bd61ab2960c7b50b1e017c91f868104564afe48f887d91f221f295ecad909862b2a95dc6250ca54ae6102826483d318740f452b78a0a15f20d2c37d06ee16ec0d243298f46176a193c329064e0e5295ac1b1256707245ff52b187c20ce2957c82f0bb54ab606d814ea557073c55852a983722942944c1cb037229628bdc2650f6e45ea43cd28910f14a9e30a91b2a54b005c11181d4a547036c08c52a1809a029a051c04d01454a7e0268086a53b073c94dc1cb15614a6639e82d8a1db43bc87886d721d94956163837524aa245a944c91b1251465e0bf91970af930e607d928895d330e457481b914c130e60d881cb18714a5e3228200a52b20cc2ed449787b6125a949c1b117fd4a2e053820b009a094a91ac5930b2a10da2eed2352515176e2ee85610bb54a46498889f86ea22ac44f528f863a4a36495889592222252945d28b148a06ac52f528b836206f458152898b3e456a943d2872512073c0dc8a54a5134a1c52f81b7156d4a1e0d881cb039230120cac17d032948ce91981cf0396071451d52858b761752941d283039206dc0e18a2ea5074a0c51d81ab14a94a0e0d881bd15f14a060c1817d010949fe276874091fb245447e527d809a029293dc7eb0d9149e61058012a4ef0c5c0f9527587b61002939c633087949c601c843e8ea3181c0ec875124df219c47fc8ef11fd49b60148114a4d719042fa526991c622264848888a4cf19440f892658d9e237a442c9131109498e4ac81af12e9498600780110149497e104827ca4bb2474463c911118d45c63da9170a4b717d43de873b0af949664ac8997035a25d292bc2b11333266458a81c519554956493889aa4a70f1c1fc5251873e1f12927c91311691f163da87c4a49b1ed41d287c4a4931ef4924524b8bfa118420b52498e6e15f2923c5fd08c6194a44bc34f10da244c44b476b8ed61f62922c0db022902362e083eb0fe502260448009011945fe1f1917ea487166c20e84aea4830f7c3dd877d10361fc291fc3a90d021f220d1c17f03451f6e3dd83df0b7220843f8863d0766165c3ed92398cd604722a9c5b92471125e10482a50505124e2498553092d48f63dc859d0ebe1f7291dc58f0cf645c291cc7bb104248de1ef87f2a46b072c0e281b9145d48ce9198a4503862ada919c1bd03922dba918c5a10fb504763dc87d90fb61cd430985f4822f045c005811ca45f186c205c2ff03cd10262058377081148b60148430a45719c4240522980a2126c04351dd80864772913c7bb0efa1fc42b58740a44b0a948d551dd8a5a4772911c60f085d48863088664a43f1b8c3108654a43b17fc0ea521b8c8e07f290cc32b03fd485e1f287eea42b1c4c05552138a0614242be51f98c7607f2000c00123f148463b387aea41f11ac906c6390899482e166833aa41300a408c48cb9226237a41dc83b1196153a903c0db02a51fd63dd87f4913323bc44c52058056004a901c4eb0af9480623491fa9e1f1854254843681e3082412540038006000407848ed922623b2786cf0f1e1a15f28ffc86311c122c630e802b0865212e46988b081e303c4425854e90c7245443151fd88d647ee31c844a90d703741ca483f907e21aa02bc18300ad47e62fe865323ef46ec20c51c980aa029242bd1c910ad47d631f91f38c8e09fa8f8c01102ad47be33586c8a3db191c22551eb8c8a07fa8f4c0db0299479e26585d490a7166442951e58776064a8f1c10d01f6004a8f0c0f7020e004a0c9c59f0325477e2cd8510a3bb190c22751db8c8e113a8e3c17d238d47663238200a3af0ec420351d58b2a132c25748479212211a8e9c3b3080d47160be91c491d3242447451bd8b2a12ba425d1bd109524ce4848932a3a31ee43ed51cf922a22b28e6c64703fd472e48d8878a393249c48b51b782fa46da8e3c5a3238b0ec40ca51c39162234c43451c1875e46828dfc8ad237b2454464515d8b4645728dbc5a5236d1fbe3dd87eea37722b448a88e0a37305fc0c180a4a36f0efc0ca51b591ee46ce33586a891e723cc37e51b1911a244448e51af841209fa492c5f10be61b2247bc5e90bd61b22479c925124e23ca420c84111ed46461d39190a35b45a448b51ab875e10028b2c35f22c946a61b5831ca34f0d0c8d2c389050d468e03f8194a3430824128519f86f60a1a8cec7b9077a1a943ee51838f6a460a8c2c3c52309213e48d884ea337462c1fc5199814206928cbc0e30345222e48d888aa2df45bc38051958c7e010c22551938cfa08aa8c8c5910cfa1f228c7c2cd231b08241da8394a31724644525189876e04048ad5187832a06441db8118a30b0b1c18e51838b221f1a8c0c10902ed45fe0bf81350345235e30c84348da32184367c91310d902ae36785ef0da102a6054800d015522a649883f9108b211445448399072235c2f3517ba2f61f9a8bec13902e945ee496888391f2220a8bcc26511e622064938880a2ef036c009517582fe06928b9c4eb0a2545c637e87c922df23d448cc91b123145b64938856a2d724bc42fc8d510bd45a64938924a2cf0de419d5165875a10028b1c3b5049945862f388df1226235a8afc925124e228a8aec17d0102214e1dd81949087210c429419382fa040c0c9515b82fa064a8acc47b0959455e33a838f0af9) (ReplayFast.packedGroup 6 0x4daa8fbd32f0dee47da9c9c8df249e49ca975c625087a17f4975539187d617048ba538f8bfa194a9c6c59509594e2e2fd8652a497006492553898c0a10629c3c37706854e163078432a70715b42ec409384b2024a9c0c3b122b54dfe1ee819ea6fb0b3c072401d89f600729bdc2d301c94de60e38968a6ef168c0c846578a2215cc25746558ada17522efc6570bbe19529bac5bb03414dce28688d6a6e317040d3536f88fa015a8d3c3e1234d4db68dd936aa3ef49949b5401da6d617f400e91f6a65f00c4997536b8bfa1942978d2f125fd459e8b38402a497123492547358f661cd43d852f9a5f249ca9b4c5fb0cad4d9e30a8432a6cb18d43858665103223da9b1c83108113976032801295832b0470881cd1cb94d2641a8408a68316ec8ba53399066102296fc599076e0652960c8190bb548fe2cc8190a47716e440c89098b2a1762049c093121207c28d1c56b0a25466601992730c66096497c519384de297e32081fc948b2adc52f81ad1489464652381c715714616323844ca2af189c96f49278f6a48ea48dc627269104ae2fc812a922318ac99c490b87524b0247cc7bf22ad23be1d491928c031b74300434180720d02464c039119123763da923e8ed71ee43b547db8fb6154a46dc5a323451f2e3da87ca831305e40c448d5868e46120cec17b0339234e1f391988fc71edc3f147e98f6e1fa23f2c7b70fc923463da91908f8f1ed43e347c98f6a1f223f3c7b70fcd22ae231934090ab22ac42a48c391aa230a002c8d3000922ee46988ba918323e4460488d9222223241ec91b10790dd648d8374917f246c45f455f924e157a448c9271121233e477890a8bcf23742f3489d91b6179a2afc8cf0abd20f6468855e86eb22741ba4005907a00129b0c5f30d514c860be9320a6bf18fc223531180664c429aec59925094bfe01c92fea4ff1ef493f52a58c064a92939c03924e548c63dc9230a44b0f6c91252378f7648da90cc04124314d6e31d922090a705f442940e5830203923a0c7bd0e811fb63dd87ec8fe31eec3f847f38f761fca0c7c17d031d06460be8190832f05f40cb46758f7e19d23ecc7b90fb11f5e3dc87d68fab1ee43ea41a182fe06820d3c17f034d067e0bf819e8fbb1ee43ee51838756460a8f5c04123d514b6321852ca5fb010497e408d8f7602328ecc04523b146762d0919ca6b31294219535787120e0c19d535581b64d1495653538c4a4bac21d535189d614ba9a7c45d19494d360968012a68b025400951bf88c64d12438c75f106d095617b8394849f093c1bd82548aa314dc8df8550909b1b5c32640d9806a03644268870a68300749a0518f8022020a465c63f089522d633586a683e718940f988cb25750bee30a82fa91430f848c74875914221d2436c5630a5d07ce43688b503e610fc189851b02a54d2e32081fea693096c3719266a68f054c00880a6a68b007492391bb26814d0e00480a6a3d70cdc8f5432d865a07ee32281fa8d63168c35848c5923623129a0c5fd25c14cfe28e8ca8a67b49242be80e309e94cee02291daa56f037c2be450b8a164ada11ac66f04694ce6988826125f14cde31e9304a52f010419b9296a66b18fc22753338a3e10fa998c32b23994cbe31392faa65b01442be532b807e113a994c5fd0c421b8c32853078c8a4c1a993c66d0af904ae376865081b303640ad812aa62714a498952778c721144225452d808614b4226474b8cf21d2a48ac59b0a25239e48a88e6912f0c5c44b92768c03088430084912631221644282a2a64b0044056489b924e226c1ba53238c72111a487c3df103e101a135c26b07292436305866b0e061aaa466c5f30d99232618a92fe8a9f059c2a748ad8ef2243c43a45198f1a0cfa28ac5150ac614622a7c4fb003a153c46488cd122a234c456890d0832178c3bc48b78f1a14d2424c093109222da990c59f03214c7e2f586cca63b15cc2b6852ea62b0e2413e4885910a21b217dc02526290bce17d82f307294c6e45684fb122a23242a853198cd21a121a0c31906824bfc978d2f111754c5e305802508d24c562558432a62714942be53118c5610f211ac269046a014c10a530f827a05d2986c77d0be94c2e3819304922711a433247758fc21dd2487c8a1121d236648a88d90bcd240e489890291e322ec35c88d311e149de3189276a61319ac3555307865a07fa982c66b0d99481e0b59206a6071c0c366477b84220e523bbc18b023517963bd85e50eed4c06318831903e54bfe31981f2a5fb18ec90c52fb84b207c297cc8bb25e207c297bc62f0a3a10fa97ac3eb25e717040d14241848208cc1ca52f191a621ca977c56d09594bb62f986d2a5d7194c92788dea5d3096c0f845378c0a13e420c45358a6a15ac29b52e7808a47b2972c4eb0a654b8e39a86190be94b8627d8418868318bc291843e867f0cfc1c08340a5bf0c5c0f992650ca94b7636686d3102e1fc2484c86f1093242442452db8016001c0a652d9800e053a438c627006a07ca426c87111de213296bc03f08950c463c2878702a10c36188837906194b562c992d38b6e17528e6c04523994b4609b85bf0a654b3e081859f0a254b362f3877511b2245448252cba592369c1d48cf8a5930e7c1cc839b1a0505560aa8ce19012200c674415599c21ff4671415182aa003c0a852178f0e485a963c02303c1)) (q (ReplayFast.packedGroup 6 0xa34485554f881255361ed82bcaa970d94aa4c8270809551e1ed83b12a8b0d944198404aa870d94a85554187664742a9fc8330bad54f62b185328fd316d41eb87730fd154ee2cc88212a6154e61d6835f080954de14782050cfe018411555358d6a54ce1eb85b50fcd54c62dc85d6aa5f0f7c40a8404aa5b1acc493552b87b60aac20055298202063aa93c67b2a4b12fc47955238c2e0792a81c3db2a0521561d394530e92215449194feaa43032c2ed551f905a4742a8ec58f0f91546e102941e8e771cec27a516b851e525239ec73d284d1fa609487e922d60672a8cc89b10ee089aa8bc3610809545602081f8aa27185c0f155118f0e1fc2170c2e10311543e2c99456aa1b039c0c7550b87621012a84c079238d541e1ed82ad080d54161d9882728c5540e1559164aa030814147822aa9ff1a042c787caa9fb0efc8e854fb8b7220642eb48dd8b1e2372a7cc3bf032553de3ce8534a9eb1d24a3f54f38b6e1762a78c82528d153be3099308a56307d4958468f8d321a3c2fa53c587b24f1299cc365267151ae418946a917f0e943a487c68aaf23cc37e8557117e23d2a76c3af296a524aa75c6b5124d243e159890ea9870ef4a6154e989a616542ea54e580e65392a73c6b50fcd53960338012a9c71d7ca6954e189a601ec352949aa9bf15b425954dd8966536e25794d98c2a10d2a6bd19b0f8d53561fc918b0f91534e1de88250b2e1f62946d28d0fc952fe41794bea9a3042428954cd8b325332a67c5b91026175aa66c85322b6008403580f3002551fe1d2947f0f8d530e2cb94c2a997186421954c9807a0a0aa5ec3bb2979531e2dc85d4a98b13bc07254c390525232a60c829297f13742ed54bd8b325102a5dc365080152ce03b818f29660942a5cc3df10360ebc1b28404a96f0f7c1d78815080e52d68db85a5048a4742a59c24b01fe52c630b81e6a95f19dc3e454ad82020c2aa30c3af054a5182a55c4eb0a6152a603b91b6a94f01dc0c754a58566528e4189492a943176ca4fc4dd198d52762cb9456a9371954259549982120c2aa4bc03d0025525635a88f2a87317b4a1c549386ca1022a48c4e30bb5523e2618926a91b1a748e8548b85fa009c0f351e9808647a2479c8f30fcd22fe45f8494a74718f49d1548987b20d6c20054878b7645faa32c7b70ee60b1ca32548587b20d6c20254838766518aa27c3e7289d52063218446a8ff46c4175547d861e51ee1c4824ca8f313ac287547787060932a3ac059031151ce1ef8821080d51c6419946aa8df043c8ad546d8d022e92a35c361081151a63b087d8a88f0184a2354678ebe1f62a32d2910fd1518e155946187b6101aa2fc599270151763b987e4a8b720cca265459858e226aa2bc5b70bad515644d82051b09511e2079453288e124aa29c3a10b120184a28c0ef0311513e04e9340a89b164c2eb544b813a0a0aa24c8f7282d511e4608850a88b230c4905443890215f2a20c077032950fe125820d0d4d50f6289850f287700a49b354398be61a9aa1bc35b0811078601381e0a86b0f5c0ce87e5023e1dbc19e54338c22078aa18c599238950be2cc81949fef010c2244fcd87b20d6420240379fee00e401b8fcc9fef3fdc01a8fd4a85b18249f3542b803e4fec8e18536831b008408d817d031a15f28bbc03b22ed50a631981f0a84f037416c4201807a0802992c03b264a055aa12c5b90fe1508e01f88caa71313fc9c44a5f807a297aa10c6270ca5507e44d8877045523362f888cca83b1c34332541b80460792a0cc61b03c5505e31a86649227183c48954058c3a50129ffc02727fd50562df91748e731ce416c477780421ddaa09c0270c360c140f35411804a10c2295c52b089d503e2ff93e6a81b18740158436a817014491542158ce60852a04c5ff0c421b8c9eb93e6a80f188432953f384da4fcaa02c02b0869500e2339358a803183c2369358a6e700a49b95359804a4d62974c62d25d14ffe30882fd03cd4fee17393faa7fb010c8fd53eb8c724faa9fdc60703ad4fe623d8674a7ef18e433253f5859a0cf29f9c0c905794fc631c92d6a7df29ec53e87f914fd4fb6065872505854fae23592d6a7d31bdc22d8650a7cb00c49f253e7802e08740ea53e5809602cc04953e38c36079a934c2a324d2177a9f0c5610a654f7e2f4844aa7bb0ed48d053db826203929ecc61103c94f5e43193b4a7ab116465253d38ad61752970c01f0c124b8417288b3916620fc0eb53d18a3e116421f53cf8c1207548e18418a79b18740f353cb875e10049e4c38304a14f1e3928664a6db18740f25333847a079245cc8cf0a3e20ee41d88b8a5f304041db85a322b547de13a80a6896f189c8fb44b18962159425b42798c6600e412d92f8840309e4320820094bf09e452f524ba6da492a467c037266522be3aa85f48ef31ccc29b8779119e22ba9e2c35908014f0e1ca823984724f0633793b0a6230f64201484980664c4412e8848a77f0b3418353bd8c8a07f29ddc2d524fd4ee610885f4a76f14843bc53b591c219329b5d24f26d514362868436a76717bc35353b1809e08529d7c3dd080d4eb63b3850ea75718d498253a98ad614429d3c3e507294e961ff82c2a74724943c953a18b2e1f529cfc37b03294e760b48a72a7370c940a9531ba63622aa9ccc54319854e5e2c98510a72b164c2be536b91be) (q (ReplayFast.packedGroup 6 0x1c5c75680630d5a1aa42f7838f070a13fc14181fc89ff199426791b880c73b34770860b071e0e142b4857700c6199c760827f04b61b4434b93ff1dca3ad428b84ff18c51b4638b86671d82096c3a887cd0da11d46764837d070a3bb420186e507e635b2368c37d071650ccad680270615199e1be838b0c7650ccad681ff0ec2009c1ab830a80c73b8442387170c163af4368806309061aac3338609043a1f0400c837d071650b443088691d923bc43e6884b1dca0c2441c82e70c561d44768840f08d633ea778cec906fa0e1477684030dca3bc2434c5710aee4c1c90c8ee91d7214cc2908c5090971f3477287330f363ba2423cebd043a3b841c783851d8209fc77e46d19d7a187c31d86391d823b4412d8039285a1b440f840638c124f9c304821d0032219443488471096018c20b8eb127d611547684b958c0219ac3838b952576182c354863506fa15c41c285690d92203c3ec87970fe14aee1828ed8a4f711cc6524dc38e0e4c125cacec5060a1804335870706fa0e3c125861724f6060c0c09205070a15a42bb8ecd1db218d48fe8ed1002617d401381db1d6a144427d8dc31d8200e45ca879b0f3e3bb42018ec907e6325a5caced102fa15c42bb8ee90a5e2e526e1ced102fa15c42bb81ff14be1e047588ee90a5e00cc5cac51d1076370c0748b94a4f71144a0b8ed8860b18041c7818106fa060c18292bb27ae5024902824b24f5502622888cb1da2115c76653d7860a119476a52bba5763b147568ee11d7a1b8c31085ff2b5e503a95dc3050302060c90284631d9947ce1c78385030605fc05691f325ad49ee30a927a9093012c0598848860b3b140c08183060a3ab476692051d7a503ca0488631dc223840c18181240a3af42ff85df25761bdc76893d71da956ce01492c4a7af119c465527b89464c228ffd1ff1ea10c1676286010bfa06040be927b0ca646fc47091cf10c63ab475a8019285a106429b8ebd09ee3b940138305023549ee30f86210c464f5c4708ee10bbe19ac77486d50dea49ec77653d78302060c8e7886311563ab475a942d1d7a009c0094f598cd649aa79bc6151e6d3d4631186529e6f128c2194f258bde1aba790c51109f632d278dc63b0cc93c3638b86649e0b0c5c6374f018d5a1d7c2894d2d8dae193a300c6011d89349630d86968c03180476e488793622cb402e8d248c030df41c782512b5a180475682211e1a34b44658ed11e0a12447808ecd0c0600a4952886311c2221c76c86ed0c4a11743284887890615a42bb9223110e144a782c6012b5a0df41c782511d5a34b44658ed104423c6c7824063809602cc0314f1b8af615a42068455096a3492696d5ad1d5a3c342bd85691e36103424884b51a593c6e2288f011d9a180c23684671db23b44376862527ae4a92696c37d071e09447568f0d044234b475880b3019a26ca696c17f178e05f45978183014a13646964f0d84420df41c782510af615a42598ed5091e03047794f059d9a00a475a822102fa061c5984d2d835e34b2779c0d71365221e241922306fa15c41c2870d0f421e943b38797247a100c3f888871de63d443788d491a3e1ff46a54ef39de60b947904ef38de23bc61f98d1e910f340433d8d028c030e3c1c28ef10506095cad6818302fe3bcc7708ead0dba0884151888711ce218c30092a51e033b340158ebc9de702bc0524ef19e4a3bc41be838f04a256b47808ef3030605fc621825d015a3c12778cef106fa0e3c12895ad1e4a3c0436e8ef3030605fc952886511123c340568eb09de30df41c782512b5a3c947808ef306fa0e3c128818302fe3bc46214f0d84ba02cc1514f019de63c042bd817d0ad22c2c79b8f1b005212d47868f589e6f061c7804f258ad215ec0c18181240a12d41be838f04a23ab41108ecd1e1b12446934efd84b6310a778c25d015a3bc2779cf0d1de63bf2786c21d04423c92783cf0704ba096479b4f078af615c42b485771e0e096c78655b1830605fc05655af90c6238432755ad8302060c0094ef3843e3bca3b5c59d07721daa41dc51d10764bdaad5c10f02060d9aac5c1cf2b151a5e17f81e28d1b1a3434b85f4ab531854309850eab4f208c1df85a52b0647443aa8768ab4b167c02a804d0afa0dfc0ca55a3a36e0084aac55a1838e073449a559f8282051c009559d89d61442acdc20f05051da634a868b0be91d6e3ad87690be905261f185bf0292068aaccc47708e218e4227559787c604d40cf55958b7e04dc0d055938b7e04dc0d1559187c605140cf558f80fe065a117c5730ada14ca114c22f06da08a2ac6c963035e25f2ac5c1c503722be2ac4c4e709614c263839308ab0f167c412875f2b0556163368480ab070efc3ec55818ff223caa7ec5a529f955662d29558aaff0404186557387360a2cab951b18b4a0efc41187d885df46c4177557d8c261aa4abdc5f30ed955e62d283bf10464742ab0c5a52ac155de1f482858f0a16f43f84281850a0e0c140557582064c82a94c3b72a5155ce102822aaae3062402c80ceaacb20743619564aadf53ec730556d811e0672ab5c1030a2155a609d8174aacf16e440c956587d21fcaab1c599231155860809558aabf01e48db555d904a176aaadc5970b72204c2ec5559877e456aaabc3bf236e129c918555580f20642a8fc5972a3d554e1ed827eaaa3055c0ba490b840a) (ReplayFast.packedGroup 6 0x171e381803f1da200ec75c851f007a3b0431985710aee14c40178ec51dba15a476a845904f24f441a08ee1117a3ba443a863d2852095c98185d31dda171c66b4703809605fc93e804b0ae215a40638ed50baa1724a168ecd08be329423b837d070a1c0c20087a7080d50b60c08183004a004a9f4c609003e4fa2a07c039122122ce02580c71d6217f476e84a71d8a11441c78385002a008401180731d6a3af435688b31dca184c3e693091dda3b8414186f5271309746c248b3a7120ba445941d5803e18240ea54038c723c363058f0c93ff10344ff530b8c724c2a9f4c417238607529f3c1c7037628ba93bc1af1475476e8ed893f01d6257a8edc0ef01da24d22a7c577000e18e476e857125fa153c93b853323b54f9631c871708d61d4295dc615280546e61c78385257646e413e53d788ee32928dcc0c723714f1e24193078bfa105a981c66b0fd61c143654f3788ce3cda971c46725014aee335863f0e0e1b32940c4a3116148060119200a4ef0e3c1c2832d29924c1a925c02b1de1486e3209304a3db47b476052058e3218ec3a852018c2e09240f24f21894e4a02780c1a913013bf638c860b0d553bce31e86cc9de308fca914ead819246e26adc19b175933ee30893c6972b26ac03089d6963f14c428f8cc2944b06040c18045002527fe2388ca4936309d4054498788c2492a205c40b03ce0bf42894985930a2da457e81b3147d26164648bff03522ac2464c1bf035a2962453c007015922160d78bfc90d32dfc425c1ad1829211e2fc86508e0705f40bf8c9b163e06b45de46d1930e06a44b645398b220eac3e4429f853e27ca291c0452435116e43e88a6853f25b40e381ad130d024e0d689968097018c003804b1d6200f414f837d071e024c1288edd1d5a00fc7688ec100763ae49ec8ebd254a218436788c925fe3b2418c879f1dd1024e14f806300963ac401f803d1d8200ec762838f070a024c22d8ee104fe096c37285230f363bb222dc29f00c6012c75886d10a7219ac31a803b1d7200f4760838507163b2419c83152606026c4ca409380c63ab476280070126116a29cc6350a9d116e14f806300963ac401d8eb9007a3b0401f8ed11d8a1b4401785710aee116c77086350e0619ac298851f144a026c981445b84b62214974429f80c6012c758803f1da200f4760863300763ae47568ec50da23b6414f825b1dc214e476a86f708b60d049258ee91d9a18f4423866b25c63b942fd939327d1211e29c8ed51d8a3ab4368857b071e0df42b482511dba12cc110848f1de514e6031804b1d6200f47608ec50da23ab414f825b1dc2095c76c803b1d7200fc1c7837d070a14e41288edd04421bb462a87111dda101c1fb8c468a733b4429c866b0e0e0d04366863d1dd10a7e7588ec5053e3b6229cc45d1da1148e75c8ec11da215c41c2838b0aee3ba41a185390a460c646ad429f807a3b04017803f1da218cc0f8886f1112211c76e800702fa05fc049829f1096026c4ba81ad12b1212e0be817f10932eb43bcc1ad1619012e031804b1da2010c75c8ec5008a3b0412c8385011e0e3c13e8778908f088437682a28127085c0494779811e1b440bf80cd033625e2025c08f0da2018c06687790082012c7604779887215c42bb817f1d7214c40cd851f13091d46305866481270874a918ebc8097018c76286331d5a012c368802f01251b4676280bd1d591a5e2318ca48ccf209c203462b8f1a14ba300c80f0fb113fe12c8c6088a727fc4b2806113610c164cd8061131d018e03183051da90fce1738c44860b0c140c081831d5a1234766920509fe3af2182c063060a15ec0c08569030613fc75e9205095e3b440c18181240a3b3422983f289ff0df41c781d104963ab4762821d18990fce2388ca2860b0c141f98ed888d31d543ec43f388d2018c30084ff07e518a63aa874089ff182c335926b0e06191c2bd8569071615dc8e689130f0212bc3a087550d4d0fce23480630ae215dc90083f326624c1c299959924190fce93b91fb0af6018c2b49201095e11a47628ead1daa3b8476686e7091a198c1f981830302004c00a879b0f4247348ed8ee91dca0c4c28d86290ef10fce764837d070a3bb420183f31c4911a695d927700c63b54756857b030215a42bb818308d2481400984af1d9a009c2468f211d6911a630092bb08d21c0c33580630c1615ec1c7837d0ad2092c27f84af0d5511a676080631d5a4aec762838f03020df41c2818304fe3b8412d862b240a11a41258ebd043a33b2315ced51d5a15ec2b484af1d9a123462f454f8c160e2c2bb866b0bea1e943cf874089ff18e4381891280c70c1476c8b951d8a18041c7837d0c161c5c031824b1d5a199c27f8ed11dc218ac0c18181240a3b3400c838f06fa0e14332845110923ac4ad8827f03fe0c4c2a78ee923d61e6c3cf878d1d723bb42018ec90a3e1b941f98e428a9f1994228851d0ef23b943d294131d92153c75a46679dc2060c0c09205071e0e1431d86390c6e56b4760827f004e096c75a8ee91da23b342b885690aee14bc28884fb0a3a362a27fc46b0cc9018e30084ff00c5145e28b862d135e0a3c4fc462d85160a4c4dc45179352273414c89c289ff1c5c30585690aee128c236943b1e0210ba031cb951dc23ab4762838f070a018c760827f0c5a56c49f28eb080c73b145ca86010c16)))) (q (q (ReplayFast.packedGroup 6 0x15cc25a46c38d860232a57c919295d44162489104a9bf1584a6f41fd807a07f2afbc7bf041a0e52afac3b503ba1d94184534d82664d32af9c1d10e860c32af8c67d040a089aadec0812b7957be40b9216abdb04b4a6255eb89d64b3a1b9c37304be0c6aaf4c181059e4632131c26306e60c8aae5c0a12b95579e0ed81050619563e085958eabcb074418355e390fa2142af0d5df2a51028e0518007253d577e8ba804d2ae557762e0917eabb7014cab955d981f2042c00955d7a5c21452aeac1ff050d574eacf81a2aba311f4ab9531f8bd24c7aae7c04103f94d1e6e18787268d57361c4837b0611572e04f8012ab9303d400955c78346465c0a955c585a21d02ae1c3090616009c0f255c1859e004aadfc7650f5553362cd841d299a143aadec5a3032d56ee07c8012ab6309fcad88282ab73083c14355b7804a11daad7d15b2b5e0652adac02327b156c601e81feab5f008404355ad832a456c010929eab4b0b441ca546fa8de0c3aad0c8e910c9560e1ca820d0be955ce0d191752ad700ec053554b804a10da9a3c5c107d6370c0d191750f0a00ec9a3552f8022054aa8fcdc31de60232a8ec1db049d0bc61788394a9ff17041f587f4a9cf043c0cb46c78d8e17d2790c59f1e4150b6340942ca9c321f4ab954d1841a19d2999c02326654c0e1db9302a99f19ec261916f299153362b984aca99319eca8e54b582121452a56c41d0a29525e2fa947ba88207dc19d546f8712094aa2ec2f504a551063c0878b0be950b602f822aa8530edc8ad51f3876a0aa40ee820904991af635e86c10be945ae1ea916a91e7200447948478c4e211a439c87323e550260be95a4a7cb165ca70531b88c64c6a975c45725d51ac600486b0a7a30f54a734ead87ba3ab2426c62110991c0e0d887029ea317ec7a846418c0e1902316c2910c594f3e1d9954aa75713acab5539b839e56829b8c3b729594db61de94b4a3ef03248fb536b803e4f3a99bc0e127354bee01892fa9dcb16d47724ee187a23b82512c3b914494cbe01c9428917f162c45f5317876654ba489c639122514ae31f852aa61b0ea4a7f530b87765102981c59f28dd4bde2cb94cea5d30f749a0524da336493246dc17d11b5234e0bf88d290eb0ec40c942f785ee21d2286c6190a194b86015936ca5770ecca8f527b8b4a560a8c2c045230907a601581e8a4370f74ac951ed8b76175a8dcc8b105f6092a8ccc1952b46021a790d15b032a01348f14ee587ae1f92770c5b128b93b462dc83e50fe13b362ca84d10ba53b263b385129d830eeca664ebd80ee54a275cc81f246d3ad603c95749d631b0c40b808c9d5b0ac420348f387961ad414988f29b8717041f587f09ab71d9ca684b1f826a0f8c19c4a258ec21f5a4ffc3b307ba552a48dc27f05060134a4b4911876a51ec18448bd8f0a1eb245dc5a3032922ce352923089531e0c986449d87d6170404687f10d7e4c321b7c3eb26e10c8624e84a90af90c7e190836f063d21d606e87388a1b00a4286484d8bf22132439c03f1d5921be335863f0d911c0e0d481b512d9190617481d68b8f1f84665454f800e112a27fc6c90f0a520225bc4a30d4d02b601d80ac887b2c64151c1ad176d012e28e8cc280670e142e3838f006609f47628eb109fe3b02019c6411daa00cc0258edd05463b4498b8ecd08be289490080211d7a3ad4970854f1d910a8e3208ed50b8e3ac4762804b030215c42bb8183087211648cc8ec105463b34012801300822c7c75c42a39daa116421c89fe8067190476a85c71d623b140258edd1db21bdc23282a31da211d4019862505f610f49b58ecc8547190476a8ed908ca3b1437b85c71d6202ec0258edd02fa060c3818a251d82096425b932f1d9a21bc25588890116085c15147039daa3b642328ec50096001c0128ecd08ee12dc8f646418b8e012c76e838f02fa0e1425387030c8209f4141870710e63b6443a8ed1144a4aec46580150042008c766940911663ad475e808909f6085c9e7487590e63b64381804b08721174ad6802524f521ce76e85c7071e0e1432082830e0e19ac381804b094e0e4c2bd81810ae215dc3059201280247f448686a71d7a3b347688217003e11549e784f709f213ec7728eb50ec20632320c70310e647e443987030b8e3ac4762804b1dba3b643208ee104ba1b8c31088751da2289495d80211d9a3ad400ec463003921d60c08183087211746b98013004a11ca320c8731dba19046e148738e06171c7588ec51dba3b0412c803110ea3b44a148873117622f476c845d12224bdc7708ee90e0e4cda45ecedd0e06171c7588ec1006221d4768804b0e2e5004766845512224eac77048759d82012c76292bb23723b34770887527ca3b6243ac5fd08c6246a381c04b1dba129c2e38ec5071e05f41c28183000e00bc045821704923af4381845105f63b3422a846303aa3b4476c8861144a1b3c760827d25d24c2c770470380963b740038f210b8e3ac4762838f070a05fc65284db0e0621d47688a25008609f46ad8eb890eb171c758838f0ae20e142bb817f087221d413e80411d7214c428f819b177521d676e8ec50b8e3ac4381802f10ea0104760891128523b84439866b11763bcc97b8ee890eb10e42b8857702fe3ae4298851f03362f6a381c25704ba0964770921b1d81171e0258edd0e06001c2e380c71e41) (q (ReplayFast.packedGroup 6 0x262ab96c28d132d5cae2c285830b0239c2943c5c3250e5cb4b95572f8ac60392b96c1b5039a25f2b95c9370376250ab92d72513215ca614b829118855c9e1cd839f137554be006952e8abb08142ae57258516263ab91c59f26155c860078007023555262d9812903391d5e3ab954890f3540443c93d0ad231674b48571f82fe5c2c0d35655acaa24b2a77d27b29de53f2a58c251004e52c2b8ed2e12a264b1c258571ba3c205dab8cc67f00c208a2197c32f275d5c5e9e89715a35a5322b89d1ad0f9155ee309957b0d4d5c4616396d4867f04e40fa833eae1f4b1c0f0818ea757167c9d5570d8b3e0652b0ac3b12c295c2eb7e8394ae1301f407f818eae0f0facb08828502a55bf619996fc865f370c1d8962d07d617040d1832f2c3e4e44046817d0f765bf41ca80530482063c1429206ae0b3e6405e9004ac6b0024b1a57038012001c052570185b20e52b7fc6a30eba1f5aa0cd4192a261f52b7ec0e1253151461d19450adc3556407996e12b2d51462c69450adf7184c3b64c25836e3092b71c5a301fe5b8ab7cd6f9038606dc58156f996de06ac60248a991523b82b7bc39f068e22fcb7ad18b24a552663b39498ade7081494756f1a5422342b77c129113d5bb62df95d2ab7b0eecade56eba4fa4d2ab74d36d275d5b9e1d79484aa9b16fc97247c5aa9a101210dc3a104360b9c16e87c4ad430f64b504b1f963e09b4acb56a387660f64b5156e58766519a863c261218d0bae1cc82eaadc701fc0c856e1ab46572ab6fc13502e1156612282be86e745a43db855906e55b761cf87c8ab3746dcad19199253e566ab6dc77f09e214bab6cd00708ba400a92dc64324b557462b695d0adaf2164b6ac20507420dd29d7c3b1275d1f2e1d287caa5db17c497656d3aab2568c08c42e3a3960dd41718226abe308141d487b523960dd416e95f0ada31e343d656cf91ee22d2b66d2490ed922ce1de88b288d30ef423456cb877a0e52b64c05509cf166c25a84e709655b1e30b86a6ad8b1ce4b61c011001e029ab60c42900595afe3c292e4ad7b1e1c3fa44e7883a139ab5dc34906395ae61e69458ad6f0084089473f8e7e13cc16c56b58d3a51a43eb56b385aa0ceab58c5110a261d8c21942d785ae0e52b57c01100160212b56c01101095aae3a4858b01da51fab54c3a529915a9e3a288d8ad4b1e343d856a3904e5a861ad8402a8cf1674a3354bb87ba52ea283c507022d5a7e092889ead3b0b4c19e569b8d361f52b4cc77311a95a562d09694ad2f0decb3556958d421d743ea48af8b4248c43ec86910d4222bab49c6390be95a463af87d4a31f00848c78776ad1f206c3f8568d89de13b416c568b872a014e13b8052a51f0f3435a85b128c9227e1e88773251e3b823e2c89f12461f120fed597026a07f458f5689866209f2b43c61103cd5a1616a875724fd4d5e1339356ad071e3409e85190a4614d2b40c611049d59fe3b187570d8959f6306876cacf71d8c3d956798b2203bca7a567789d64b42b3ac02b279959ce1ed82a5080555263b185f4a8d30944126802327c51d4e2b684ae8e9b0ee4a3442158772085420246c390221b0a363c3b906c255222f1c7530bc61d32362c6c50d8d584eb349613010d59c61cd822aacdf001c08a566d877222443ee566b850609fc01e927cacd300340038086accf0404a0d9528a88b124ca2288dcaccb3bbc3748edeacc718f4adc8012acc33b9c3e18edeacbf083c036936eacbb19f4b22565b883a477ab2cc6130d51595e0208280acab210437c50bda57e1f12837d0d1217a088c8375653a57e08b2b28c6170d51525e16687650eb2525a3bdc7bf0ef5593e2f786a8828b051409f8012ac9b4d2c020827cab4b1ef4ad2534b85064d2c13e46018b420ee43b08600a407166c901564b87d6577ab1ac007014d0856b1a927a80a7014c10a558f8b460edcac755bba6060edc0be85a325f2236c35895bb2851043e3b3859f021d506eb24941b060d54461f29510ac930c1c30d830aac8f010c0a95645875208ac95f87ca821f043c8b948c38b1e19ec3e548918612185cae1455d8456507c43f855d092b230c24a4373879a45a444883731135590e40d9610ac83206ca9c563f87be207ca9c563d8cc61eca132c3d50d6a0992b1dc3dd22e950b62cd84aca61b0ea498692bf285907f60fe833cac7320c415e56378aea159c288561b8c6a586ab1ac3012ab1155e261829507aa1ad42ab56338b4a556418087dcac6323a447152b182724ac2b17d4770805583e1da81db2c1d58b61ee8404ac5720ac204562990561a7439556278ada01ac02b55c589e21dfc3ac95c4ac4b02343ce94feac47115c8175621859a0ce2b0fc1a3007645d2b0ec3b5021601f40c752a1922e45a47704fa7a542067a05acfa71f2202d4802561b8c6e1fd20fec64503f958664948ee0ac2f13d42be431f912a0c7ab0ac3df0809584e00581528ca7114432956118f0e370a8f9c5b127a146361f3918c8d331a648f9560f80fa092aa73c59f29cd07ee0fd91d903f2010429a560da4de1d3a3f1c39f0f8d1a263b091b08ab315643f246878d3a208c51245e18d121784343437386e61f8ab05c76702120c32b04c63d0f25581e33b822aac0b1a7c127449d811a1aec24e56038706094ab00c69b246157fe0128510abfb00ec0b755fb8276110c29a55f98ac6) (ReplayFast.packedGroup 6 0x8a42ca83af19ba337c20250bb8a965f3a66fc3d92f8d33761d783df0aa6100c15286cc90a340b480e845502c240ec2968fe08df753eca4287928103192c3cd86370f2e1e7c2f586610c22197c305860f2f8608a437d90bb198a02042a38ca481030fbc654867d198a449c1d7962f19be161414482a52272016404091c30b36145428780e70ad615cc275942d097221442a0925690a32c7463283ab0312214442086ff0d661ad491b8cdca3872c6c0e2899ea273337cac451279892313c2a0859b28f2314266fc07b0562093a37dc64b0f3618dc3cb879f0bd61984308865f0c16183cbe18229195a1bec66f4c75a386106a37dc5470a823344bdf8cd8845308a437d8c75195a334466f854d0a8229ec66c887524362c840d78bbe98eb31d433d83ef195242ee4028cc49953454c88690c322520b9c00f942b08aa4fec89c88670a5a226485d816106a131d637d8ca3197232d42a6854114e232dc43a921b162e06bc5da46fb8df61d2465497d318e932a6893867b195232ac402915589f244a2654c40f2fa2151c29e8ce30f0a335a37dc6fb1952449e656854719bd32a633d9153224e20142078caa8df7328c2a38cb8845332a4be08ca52f9a08a463a8cbb196a1d2437d867d18960ebca30954518be0f7c65f86cb0ff21ad48aa46fba2a61fe429e8cbf0f0a32da114d7cd252a12e4be093390512163cbea83df0aa654ec3c284050d660e5c1d797d719a231e458d8c4f0cf6018437d88f5109e472c48c818904520ba446157d78a7a31ec66c8b1d18a219eca2357d5af9a5f5c20797d519ce320433d8749224d5f5e6688cd518f219ec3fc910d21860b9c8a957d5881e5f44a4f9490afa319ec3fc912899535f446568ca30cf65f0465397d519521e1465887f922524434861942b22a55f5629f8a6eafa70eb4bba8404afa35ef4be08cb32fa2334453a867b0a8a33343c28cd50ff205a488657d1881e152c29e8a7b14ee19ec3c293ef22515f3e53d8cd10a8a164c28784eb19b15f36bba9538af97164ca3c57c18b265f0262bc67f18ad5f2693785e2af8f515c3c957c38f36182c3cb97c2af8b165497785d2af875ef466457c18a1e15ac2eb57bf8b3651e2bdec3b30fad5eee1ee96eca49b0e6414c867d24995ee641687d8af6f164c8b957b586ca20c4b1e55a98012001cb8d5327ab521a9c3df9326ad3f0b1cb4f57b3876620b420357b187ce17049c897af834604b4ae557ad904e5502bbec7612ef95eae14c83f8af531a6cbd157a7876620acb0057a5868e0fe2b72c8272dc95e8e4119690a5231edc102929127a15e861eb819cac530accb144873a84621ca358c17d0d615dae1ce976aadff0ef4b7f5549879e5522af6c0f72bd95e7e2c991ec8c83006c3204ead875e3ab2295c0430a555e761c780330cee0df412841f3807207caa1ac5b5286951961e89464a9670eeca59535580764d52bcdc3d11aa95e66bca8a4d03822bc2bcbc3cb078e0f146b05795835e06d4518579387521f1a45bc13d116d575e08487672bae582abc8c5ad0b5e2f0abc7c8dd16555dae1d3976aac170d8cb05578d801a001c04553db81ea4f6abc5c619086d4ab62d685af13193e6602092ac817723744d740b3816a02cc05d8f98af130fb41ca4e159c2614ec70a578781823e22226c0430899552e32385f494070094219494d8956552a4a2c94d128a150c5015785a3d614ba109c2130ce95e0ebc18ca70a7632a2bc1c5470a823332a37d46f08615e0602181a0aeff15cc2b28512aefb0ee43ee577b851a348abbcc291052e33dabbbc5411c6d5dd61c0837706115dce0808176aee300440058086aedf037c08a576d8b4a1f724a6c54d129949d61d69274aed70eac69054e7876e539a381c5c30e0555fe124957eaed357648ad57678c2e1ababb2c9430a9227d24a6c54112994f6e27993daaec723745a45263aea2498ab98d73112ed0c36458842f245a186418657618b4a46dc0269198aebf18343088308aebb072c0e28a308187030c21856338c1e10d2946c3b92c650c8e1e8928d06455d6ebad8ab30a8638dabadc5492eb314ec55a5757937a274414589fcaeab161c2c18581170151be015946e8e07177438185c30bba24dc0e089568e071c0c0d78934aea726340da8954aea30714ba7c1b915e11d6e1dc875b0fb95d369449705927206d44ba40c3876e042c012818e817f5c1405f80c31f215d2e1b18176ae93017457956458d020814b22574780ea004a9edc2cf27b53c962f48f24ae8b16142c3858317095d0e2c28583141d25964b289ef038a2d924b2c1cf038e2592ba0d3792e7f265c0e28b12a6f3073c9bc573da9fe0fac29681a2ab070ed4ac1573bab9206ecb9cc1c715e12e662c285870b022e62b9bc3770fe94416882910aab934f9c5d9547d80425722442d47d110a2d9aa3ec1bb038e2bea9f3c1af162549de1da947c95f34f9c93b93e714aa070457c53e7839a4f9a93bc1b524ed5cd630a842eaa971854aa55621873a0e6c1cf8b3685f3017c02d8afa85e30be417853a78f760b349d342fd82de0bf40ba539b8b864e6c91989630382250aa37c3b5004a00a4a37403d807600f4b10558dab1656340e381bb12ad5ca64e2828b13655c96b929728ae5b0edc0be95c107295ca662d972d188d5c96b949724917701e445d57338376073c4ba573191ba))) (q (ReplayFast.packedGroup 6 0x3d74b288f651ea61efc3de861b282617d478b861f237d07967a980011eba59447b285fd095a0d3c3dc81e51df21dc47b384910006473c47086af1ed6186caa58cbd18963cbc33e88468d5f1d0c35747718f7e1ee4bb341e58046079430d92011ece12b4357cf6b1ea6159c3dc85750a1e13e465a8c4f0d02334a312c7bf0f725b1a21dce671caa196c2fa44178f7e1ee430b823f0d5d0d4692786cf25fe0d443b88773107233a433c8cbe8007006420b4001869e000c312800128263b3c92391bf11be493c4678f1108763c7c8f592731e2510ee312843a80033b3c00084f91dcd0006001834f0c4a00049754003929e10e41a785670aea3d54001850f1eea13e42398ca68007253c1a787bd0f72186ca0996370eda0b6c17f80029077186ca0982ff2c6e1db2001d6371eaa3c647a584fb00063ddc3ca8c9a8007059c28e80031075326e7a5837f0ade0e1c2b38f79080a175c2e583f51c7122e60b088b882ab055464d568f8372254aa0eccaf194e1d246394c9b9942326c9ffc7fb193d3c7676f8d2d1d8d2ab67c094131e39253e4a78aac996332c465686b518b94e3e73086b51cbd3b263df87bd0be92ab61a78ca4929f18443df87bd0cba17d21a7c94f271e3ce431b863b2cea1144a02834f0ade0e1c1c685751d924ffc084833b0a5e3b4c7758ecb1d8614740b4831715594e3e1a78b02a5c718d4a0e44ad8af2159c2579201095948be76984591dad3b262b385751d91253e76d834f0da3117476945dd8bba1c0c368894e92db48cc9cd894f13ee06fc4b648eb896622c244ec25b18d112ce2bc856724961bbc25948998cd21b5c342434fad1e59442288edb1d9e59d4a02834f0bf61d9c773434fad1e3b3c30e954b1d863ce431f8ee30ade159c3df85790726496c775861f2cea0b6c228802b2ca23b6c2328ed725c64e3c76f88eb11d219a444c889d0e663b9ca09922f1d963adc18b8167069d4e3e79c863f1dc622c424192e1042e1874b288edb07220dfc971935904a23b7c9c79318ad1f118c76d96518c2253c2adac7bf0f7618fcada8ac78e261b2255fcac7157e1a04542554b8f7e1ef4aa5443b8a3a10ea124c7bf0f725944353824909063abc00c9306ad131bdc3708f44acdf1efc3dc86d50dee1bb476b84b71dbd59062328ed6883317f43de87b905fe186c3b684f7083250868dd9420ab6b1efc1c883870f7618fca11827d0da553c63df87bd2d254fee062929e9a5b1c7c69641f3807607ca20bc491082d34b63df87b91a594e3e3df87b90daa1b5c76f8d2d847e59425b7c5f91a592c0e76784551da50a7eac696f9053d291657c8a45160606cc0d48b6e960730140df8b02a6d31e24297521f8152015a79cc7bf0f7a18742fa412b8f7e1ef409585f50c3e18fc9c7921f1eb53cd67bd93291ead04ae30b861b0256189c79a8f390dda4da2095c12b27163df2938d405099650327c8c3b32f713e2626884dd0e1a02247c48f9a9f1f11546524f8989ba1344044870709ae1b547c893fb1f1e3e24a1192709f1f3e742fc8f8f24e311747cb4f8fa5ce3e3c12c9270a22f00e488b53ef801a1202018c03127dd4fee26b8ca4a7df096488b4f918e263e429f6d22b0af94bee30c97b6a4e3189c32788df0d9e4bec9978f8928463e5a937c1152a72046a933d26714521a0450652678cfe19f450751c38762063a302c4f90c0a1d3a385c6350e1619928aac6db0cd2088c34251178c4e499a82bc3892d11404e1d782b3080d0ee61dc859729e13fce1f596409fdf0f7cb474fe78b760f740d14c81990240ea294c52929013f960b38fca83ab0754897845f222d320622a902c83ab10e422c81d491ff01e425848678efe17d2377c23d25c113fe11e95b486a318cc93841d5a23a11548974081acde4fbc040860f0c16197c30886610bd617dc3cf87970c6e1e6c0ea8fef06a2115443388ff0dde470c27f915491ff3fcc7f386d909fe3fb2433d05d206e1b6427f90568ddf007c27c82e72f924fea1a8c79b0f2e1e7c2fb86610c22183c04093ef2cde182c0ea8fef205a404c7f290290de21bbc1739001204249bc433889911fe178c2a5853d06a24fb440087851902289467453ed98f6289466d526fa54a074c7ca821727d93fbe80c90511fd6409427c82e7003e178c63ad26f03ad07560ea901920aa40943fc880708aa328481987870a5a320c8e68fdb062a3fe20eac67d0cf63fbc0ea87f9100e1f0c65090290f0a1154a40903683ab417481684f903aa007c63a570d82be3f420ecc01f03b159be3308ca4ac5f0b34afa5589835a2efaab7c59528ad51e62ca94faa7df197c66351c3a03a406436c901aa31f400422a9002a2ab404c22a90149fcf3f9422a8fe69fdf3fcc3e18feea2a70ec4b8651398ae615942874e6f9a7e1a047375127838a2c1266fd62d08120ebc15e4cdd8aea0902654c5b729552b3e2b585d290a345548a946fb959e2a340308a468aa3166c287422989f21542040c3ef0c1e182c32f86110cc217ac2f6879f0f2e18dc3cd864b2f8608a4040859519ba1bec4288ca90ff2337cab750bb801e59ba66fcca90ff25ef466f94fb27dd337e2a585452f8233543c28ccc995332b485d8a7a90a332a4656885114f51beebe284d30b2a4ce415e97c12f9a515c2eb83db0df615b4aa184b5231e05da654cca90cfa31244288a6699bb) (q (ReplayFast.packedGroup 6 0x15bc2ba8767281a133cade93691982055466b8b1d038a26820aac53f0a7605dc53c412b80720004b3a8767280903f6000967500721d9c9384039800259d497080390c3a522c2b385750a2649c4a02940d099e56f41b0836312d900e60008039280a11b476d800125c200e4a0684a507220dfc251825105125014241846d042e3ce41a78f1d1dce17ec30f938b0f5e238431e88e711323b8a01ccecb000200e4233846d06fe59d41c6830b01fa042427b8f390c3e0d3c095863d0c8a3b6c7738ed31dc63b0c2fd88b9281e3aec0f98eb28257000401c846d02a90306775851d1da500e6000967501823b6c908800125c24a041c8837f0c3a4d6412882891162120c01c872700023ce431e92e125020e441bf861d26b20944144834f1e3a3b8c36b8cac8183000479c834f2ca23b2c1c683870c6e18ec19d856f0aea14bc7618eeb1da60c5c28e8de88073000479c861f25c2085c1a78eef1e3a3b9cb3287c30bf21934b1885e080633d7c28e8f8280070004018800325c2085c79c834f1dbe3b4c900924b2ca218fc7578ec71db65a2477180c103de49a2018c003000200c49258ede806310e425c87bf00021ef430e803124d63ce431d800325c23b7c7638edb24025a2475780c10256035c50c403180023ce430e80311d8e59bc3738edb0c6a3b8a018c0011e720d3c018803882571a7c23a88b080730e441c38ec71d863b6c31a827f1dc6096c6b9865b1b0900c61a780311d8e3b0c13c8ee28063000479c863d2cea0d3c7618eeb0072455c76582ff1dce4e4c7a840038972000479c861d0cee000c0958edb0dd607740188ed283bb3b1c1c883872a9618fc761872d1dc609fc44e403180024b8433b839106fe000c128834f0c3a3ce40958edb0dd617e4018804d0c3e1ee43dd8439047a3b0c0ee91170c7a194412b8eeb11be0d041a88ebb00f655aa11ec43902563b6c37580010cee000c25c861d069e1efc3de926b0e5a11d472f40319d8e3b6c25c87bf07221ef41c38eb300623b0c935872d1dc60a0c9c441e5a8fa0392095c00100063ce430f834f0c96594431a863b025607767698ec71dc63b0c334825b11e249ca001c4b900023ce430e834f0f7e1ef437784b3000618d47578ee3091e1b6c21d40038006000425c847511d5055690896748007000425c84b3281a59d430e87bf0af20e4c2b785670006496c908412b8de61b6c7a086351e89000e000861d0056159c2ba840a8003000c000812a800700047698003097212b40aa81dd1dbe3b3c900862503ca3abc36a8621130d079600184b9095a1efc3de92010c2e18942fa86d50c3e18fc4c38f0283bf18fc2fa41dd82aa000c25c84ad0f7e0e443de83871ee23d549008617082e3becaa585f51e821234798863f1ee609fc12d8c5e82ab000c25c84ad069e3b3c24584771945000e00080031db604aeb288ed280073b3c00181dd0256055437681e51dc608f4763415580020d3c2b385750492077c7af85df11c2473c4558f1528263d8428784f919a2329c1bf83870f721eec389871109ae05547b141df8f7e1ef43dd8ee30c7e17d40a186c90c36077a124c7bf0f760a840f28ee30c7e050c36481df89ae1c447778ee70ace1ee43dd857503bd08f63df87bb0c7e2b1a0aac40302a9000e1248ec703ba188409586d7025617e41a793b51d9e04ac2fc8677069e159c2ba91cf11fa000c757823d26664b1c30d82db1dce13e42f1850f082a59843408eef0e4e34fa150c7bd0f7220ea124cecf069e4ca446f88ed03ba0794310812b0dae19a435c81ef84ae096c2918ec283cb0004769412b80023b4cb288edb0f7e1ef42b387b90f7615d4095863f0bea1b2430b861b0e223d5c7be8f7f0286135c0efc50f09f2334c66a87fb199d050e97395b4825704ac6968ede82573b3c09581e51e86077c8dd814283cb3b8c1a7932911c2473c76f8143869e548c3b88015278d04ae1a7814303be3cd430b954b0255077e2fe834f280e3d120a1d651069e1efc2bc83930ade159c47091cf02863d0c90086171dee552c92d80191e5a4c1c24186250e361ea420c87b0828723848e7834f02863dec9008f03003222ac29b8aac828723848e7834f02863b7c30b824882871ef40a186430d1e3b7a0a1c6e311c6222410b8391070e1ee43dd814304fe079479d905304b61c6c6368c6b05421ff47c3414387221ef41bf856f070e15d42918647239a0114aa5868f03be113c128891b028614ca0f2c391070e09fc0f2871b1dbd079676187bb04b631b43f08eee83bb00041a787bf072215e43de83930ade0e1c2b387b90f7612b47ae8f532ca23d940f281dd1ece185c35384170d1e552c92d8f3f0c3e18fc797827f1eda3da412d932918da317446f84410d9e31943b981ee83bb079410b8f5300023d74b288f650bfa0d3c3df8579072615bc2b386770d5e3dac33c8f690cd21b5c310884d11c2237c47391cf0d06000c77c823d0e5a20e439987451eda31fc0ee925a8cf300047ae96511eca07947a985fd069e1efc3dd863f0cf21b5437686cb1e7e08f41378ef91e5e5084001467983ca1ef43df80011eba18fc2fa81dd2ca23d9435782171ea617f41a785df11c2473c0018ef9047a3cfc33c86271e5e148c52f82571e1202dc93446799ed63d4c8e78f650bfa159c3dc85750a1e13e420a8cd318f219e4b5346af8002) (ReplayFast.packedGroup 6 0x3d1e8ba961f1e413cf627981410a653cde7f38dc525d13cae104827d23423d541254f2986c605c2791c5b910420f7c3f84f058a2656cc2874eff8b764d048bb81a29def19dcbd64eef8b72165c3f88c510fe53b8e2cc9530848f13642ed4237846e091c1ca4ce999d21fe44008c9e99d333a44038ca09da7327467387fd19c93b462dc80aa9d7f1f642b084a90fe137468ba8dc786ee06526dac3ad2a55340e1de84692dfe474462ec6930be9314631e923923a131163c38ed096df00fc2244b038cd6077a480d24924261db23f7d4672f460de41bb92270fde1afc3b4483f8b6e4d4238dc59509a61762333c3b30ccd1c568d1944c8e1704bc09c8ccc8da3031c94f44b7804a253421b83398c321f72183c66d00a212020fcc44b0bde12020f7c5bd0f0a1fb20a1c357241500e69de833d03f100c66528031007211749738ed2807300c40a18eef00020e441c9837f071a3294b208ec31d9607bc75f8ee708c63b3c30c937300724d641838eb71dbe3abc12982e5044631120f7c001071a0dfc3a18309070e3afc173845d03de3b4c29683391d760c5463743f3894650ea0ecc1d907e633f433d8d0087e71a0433e8db283b336d4681867f1ba100c676d8eef00621c8c0a1800106fe159c3dc838d0aea3b2c75f8e5d0f423bac1848ee705ce07bc31d92050cca3b7c307850f1d9e13e40ec8dc683df3bac7658387071a07bc76140319db63bbc0a186d10f4200041c8837f0062182c1268ec700023b2c75f8eff07e63b9a018c7bd0f7e1c2c3cd87b929e217d431d86590e2a2b1c25b8ac707220e1c31d827f0cb215d42b7852f0f761c6c91794010bf631646218c5518a21ad4018471b8cb218ec1c8838704fe1eec62e938f1dc51c561c883870e1609fc3d080010f762c0c6588f4f1e523e04a158f5a8da300041bf838d0f420c22320c0011e7a3c8c1738f46896f182c25b45fb800220fc7918ef704463d0a25bc7150d5107be19d8f048287240476d8641096e3cac77786d102861e8c3ce85fb05120e441c3827f1d863bac7718ee70c4e1b8c0f787330c9e31a447088d90e3619a476f46d18da23bbc3ce8eeb0aea15bc297933f1da5190697386d1194912de7638eef1e563da47b387a30f3a3d8465286271dde1c9c3df87b91dce3bac399845d08c63b4c76781431dc6190443188e116de3b7c30a84b68c83189c3208eb700523cdc76f866922c22dba7b0ceef0f3a32942b7857508ba3b0c7b08ed29ed3000475f4f678f4617ea795cca51202590476d45fb800217fc2fd8f2a9ec34cc47b04f658f46144a7b1c79d0a653d8629991849e4f11946524eff80023afc10f8ede907f000477f883f1e4d3bfe10f821d1dfd2b1e000839106fe092c17d8ac69deb117c6524dc5809a00848bb49018f4e3bba41fc2211de918167478d810d6a3a2a0ecc7330c0e1814480865f107e371433e81d89ebf02042fa4f5d81be465c7acc37722b53d5e01592e127ba4f3272ec63719af02043324ccd80d25d1a0eec0711cb905560ee815494f329e466b8ccf0a86333266bc5490a7e335a53cca7514f214ec53b4ab7aeb62ada7aac6171eb1390600592d8956f38e4720853f156d3d4e1048f409ea30274acb4f4b84120a9c1414f4187ce512a79fc5bf05413cee2dc87ec9e73209ca494f138b823c4a79ac82711653cc641396e89e5f0a541ea94949e070f647814f2d86a6482a78fc5ad27a13c7684790c722053c661ee90129e2f0acc41594929e2b01dc1254de989b637a2789c815246d3c463fd88dc9e13209c5124f0386a64fd277dd33707293be641886630f611f163e284089daf0f549484eb38cfa45aa72fc3df0fdd39569e78365104e553a6f4c6630e5d34b61ed82ad080133561d893c499a719fc8b54cd190624eba563c391158d326e34496d28f870eb43e14c75a05a31d481d42a1813a0a8263fd7132a6531e640a91d298eb115c8264b1d85620ebca394ac780020932281c2a50a052ab6413948494d30ec420049a1813a4e424c3c3df279d253e1ef881b2a851f8e40487e292370fac142490f8d3653f2478d6e52da523b63b0882724f523ae1f1813527e9239e3b394b491c749ec38e87dc919f1a74abc48b98d3655e244cc5a5077e53f4b00889891570ef434e87d6913b0ef4a4648998d3a4662444c2d92d15213641588478d3a550241dc5a300f2065a3e6c3bf032d1f0e1a993108cf30eb433c477187d6564a396c5a32aa91bbea64867b123e230424946cb86ca05da35cc3eb2ae51abe1cf94d68d070e948cd88be8cf30b341a9830a8cb70b341a983d9067119461ee95168c9b198c39846258e260232310c5710bad187e7cf80b11f61186e80480bd1f3917f60588f9c8bc70a948e045e18b6e14ba2efc76d0f6514de2db85308a130f74a0a450387b6497a259c2b7294512b62dd84a78b32175a21dd0e308c6435a20cc7950119105e1f39592882b15848ad440b875e243a1a8c45508ba408a1a7c4a7236d0d06231903085430f9c8ba427985524f72124c3ad080d0076311801c847b17a42f786aa83e7181c00f8c750c09077607680e91635055663c8b0f01d629a2095c3a90cfa16143e440fd87623c8201cc4a30c2610bc28485030e361f3499385cf09bd000e2cb8f90800300040018ed6800300040958467025603f4000967500720bfca098f3925c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0f757cd825e04e40ee57c9abda4d149a6819e9b8f4d146e357c79cde1f22bdfc19506ee4d140cf8dd102665efc9a6534581324d12afec10303265b8caba837900da57b49a6801306ee57f40cf57c587ce572c0cf56e9908e0f8c2cf819f22ea04fc2b681dd273e4c82423c0992b2103769d783dd076205f4a7e96e9108e08d415e839501ba572abe1d73d27214c868f19320af7f15b49cf573d81325cf2bdcc3b107ba3d1abd5c3bf0b4a12dc3e680290a1a10dc30a9496af4320c43285787856e199abc2c651065d5db615b91d6aed34bd48db95591b8a4e42bb3d55725295d8641984a681b30c6406c575b90665282ba3c597105a175a9e2d39128464f12aadd55b1026555ab9ec09523c61cb2b89c5b725c95be68f080130852144275ad6e31d695bce3aa86bcad97009446b56c7806215f2b5fc82511655aee22384490bd2001c21956ad88665f2a40ec81d1dc55aae1dd885300d6456c03e8f709ec3165c7b053df886210bc00393dead4f138c9ae569fa5a214c43c492d6ad3746dcbb88c9aad272064046568b83f200242195689826e4b443ce8174ad072094256559d88465672b3dc4d9258159ce416859723d959c626b966f9052176ab32c5990ba946fe2ca91bea3cf16548f356638cf614e2777c3e51ddd52ae2df94aaacc336140488c26a85b572c0d352b789324adc90446918d3a2044a7e44ed8b361d7c89c850f285a13b434885f4ab370efc2d2959aa41b00fc90647dd8b2e1f729cfc1dd273e015ab2ac0f303b9594601096ad022959062dd8145034558de2519734ac630e6cbd5560d8b5a16bc6184f5d82fa3d742be54f5877e5d82a6dc6770fee53f29dbc20f00ad46961dd81949b5b0b1ca7a4b7b870246925a7d4a92abe08f4a7e4a9d813a0a0251ec8191e7503ae0758a9d147a03bc5614a9d81d203b45bd40eb969e2a740758dac9da733a476947d185d21f42980c733276d1f46b0681d6806b00d4980474186f21f443a04eb58b2a17542b68eb500f2536c97f5623831e06441bb85610345584e2d0969aac0b135c2ed55f182b63f3aae3c78529fd45ee1ea917aab7b133c06b55b58b324b4aad9c5bb2f3e1c848c355a1876e22eaac5c3bf25e509961028264aad70e142b887f2aacb16dc94851718cfa45c2aaac599250a1c9c256554f8b2616ecbcf87270ba954f62659294aa631d5c2cf91e322e547368e69784915f209c1d988aeaa471cbc3358730a9af20bca2b54b5904a4e8219ac33506620e52a59d7712da5105620a81a2a93b203c356549b8be61aaa93fc59d0ebe208cbd186950d161f643d483790cb249fc2fa5499810259eaa22c681288946c63af91b0a92f0efcbb64dc78342067c2b08dc6a91b002c0038152a2ab123c30192a52b424552a3ec3af28c51c463888836a8e70604a72979c94ff2c9467181c114fd485eb3a84b09767039c0c448c9a42e2bc44648bb2a42f06a40d98b12a2af1afc90b47ef901e455c3af87ee91ff135447f53f586ae4fd2a37cebd296508de00082368ca30eb4328518d82fe4632230c4612c45415e1c09056a8cb0d24b4f50c9856a4322a25c59329e53c7e3ff8f1ea22f204488b451986ba14628d1c59d23453cf62df8f3ca8570ebcb394f2d87b23cb2622c5b52f4121ce01f8872893f20646224307893e0c1a095c80502550b8e1d082e28437088c10d5421ac3e571a1b9c3cd06e5505614795f08c8b1914b314263879a098aa07c3a12de5501ea979612a7eb0f84a4b53dd8b6251929e6d73528dd4f1e1db9768a78b1704b9e40c3a606030a178c00105e14ef6ac596f8a76b0d8ca4c449d902e1272979c80f28cd0a161ef881b05093d569798f5527214e4eaef95749ddf204c77750c980f6581212dc28904b6424c12c90c8a71f1ee4b654f1587763c529c5c4d925094e2616396ee85d70d1c16382eaa6d31d848ce484790565e9c1d985a5108e56ba9a8c5ad1e5d238e1df85a511c54cfe27a9442a6670d74b415331acaa54ca994c7fb1dc14c46a9e85d290a319ec428530790320a12310c5690c414bfe2699246a5d716e4ab252d98b7653a2948c82f1d99425616396aa8fc716143f150858b5a1f9a831d09520c6088c84c47cd8b4a1f3212ec7f927a1096e3598f1d04ba096c8425281858e3b5a939c4d9230d430686090d1043a41da934c71f0bb53eee0b281691f753ed60b2815f1f69499e26c929486e3247c491887d108a59c41b883f8a4bf103c377525ba2be494a927c82f0959492e1bf915aa48f1654a4d5239823e227a2fec5fd1f5d48be3fc9150a423164ca7d51d39032246a8e0c5930ba546fe26585d28a3304f428c51bb904a52728d1c75f22e5466e2de96bea333132c2ed5161858e5aea8abc7830efa1da4bd151178d16445c3f985610ada47441bd8674a22f0ddc1c191d10aca19d27d6c06b00fa004a05ac639265502ce05a80b32f0e3eb2863c05f00ba2ce27c8d267136626e433d89ba9f0f2b6426489489f072b6425f8aca9f030d4480f4f7fab960a0a7bec00d000e0212473c8e71162582a7adc00d000e3d6a7bcd45b0ed920f63da858b10793dde2dd871a9eeb0f9c9a04f7387ce02740cf46b98b821ae27b8c3e71dfd3db614592529ed720647714f678b6e3d8641285d69eb716ec9a680990341314662887f09eab02548bb4f4f87621664a178f3722b5) (q (ReplayFast.packedGroup 6 0x201453294b714c5611ec05840b308e5d4c3fd8953036a262ac23c1cb037229943fd8a62b087610c61f88051881610e3fd87ff18795f564c481b512a15c164bc81b512792b3617a8acd1e5e5c12b55c1b5129158764a381b512fd487e49f81b512f53cbe7948365234a3ca4b5582f51e5e01ac95e51a5826203cc0b84f2fad56470c8d280f30aca4af4105921e959b3ca417a81cb03723cbc5668a5122ba06e40e58a570b860a144768a6514c6609c57482b328d52b36b0e8accae2b49e41ca4f2f8372072c17a8a591e523cbca76c82729d93cbe79494a510ea0a140dc915d05ea3cbc60e8bd51836307c5f28857182d3cbe17a8f29050a529479752bdaad2004a797c1b9185206e45eb8c27304e30aa794c2f5153e27cc0dd8980959b04049ed952900d6004c09d8f28953f06e40e78bff05eb05fc2df814930860eec8ae82f507ce08248ba81a3013e603cacf807d2c3a063c8d280270ace092c1298395055250e4a1342f5b0860eecc2397e107ba0bd456687f7080a404c54f832f15d72bac516880514552bae3fd87ff14512b36566828514392b36bf08a1b159a16fc1ee915d2f725f54575836114d20a244e38a0907aa286435a952695d715244e48a0b13b6287c1d297151e3d2b3690d894885eb611c1ee921b30865f841dd81cb05ea1fdc2029013153e0cbc5668aed100a2bba566c7fb0ffe2baa17ac1cb308e0bd490d828515b90bd60e5984705ea610a54fc5bf07ba068c0a0961f02fe587493c95df238a470c2b382f285eb16b42df83dd03460504b0f850924365f848ae83bb02fe5f5456d8a9f2c3a49e4aef91c52386159c1ca82f5251619dc54a92bd1e5e2b6254fd21b22ba2b3454f8aa5304e2a42566d21b152a16fcbdc921b22ba6154566982715bd615690d88bf122e45a4c29cf1f15b161464f9984f839a252284ac3492129611ec23899cb09b0d1c4ca5847839e325292dcf1f05260e641a3925ab087610cc23984b838a61260e78b68b08f25a4c219845838e27cac21d21b30835d744ac983f838224e2a34c38328d1526e17b9427292e17b4a4d583d801e001c08c40ddab4616949c087b9104e5b9447680dd2da6036c9bf44458cba1112c1dc8291131238e1de94668e0b238c93d94970e0a566a254d6ff09515a6e8d8969ab0730b4c120557f85a60d0a3e6c5a502021d841b1977d2afe1f32c1bc80f2dfe02346e198358efa1b1262ec6a318b960ce49282d8ac4f0f9c10483bb2e121054be295cb269a589c8ba4415825a03cc20a58319062550a18fc31f12554d862f69360b00316542e784cb2d8d522e3d68e5d0f65178e1528209075e178c125861729166002c17cf7d24f95546b349550b05b0ddcaef582baf8a15ac079937a883f107c2585829adee37d2b84c3bb2e114afe1b2922491df4afc477563986ca0ec4a5d96392c59609e3fd84c10cf64d4242bcf1f0bcf46b445f4005800a179a11dc857117d08c6118823b072960962f885f30d9b1b34a7f581b8cf619f469556ab81fe01f48e156a189ae461a61bc3cb079230da8bcc5992d551f2e1d796a086db162c3a487ca86d31ad433d84c3052a249c37e836d06d245e2b07d411245a48fa2aac3b730250b8e48c87b52dba49442aa82e29eff0aa410483bb07ce05fc34c95a52c1e1af41418f7f0142027cc0d95e8b047572cb2f581b8ace4f1a744d81b1d1160861568cd0b03f471c46d8c3900da0514be2581dabee5c7cb6182d8b0372b540e58a14b033206ca30581787be206ca8b4b1f859a2c7aa93c5ad100a549ac0ac2cd03f95e1640d97849f33597c0094f039e063e6479657af8b2e20948f6563187ce5ebc7ba518b91a2462cb1858138b3250bc8ad8021302121e633e8878b0230f8cb20804d2681603eaac8dc5236d31e61ef8c78b01b206ca49580b8b4a2132398c68d0e61602699c871f2529601e41791ecb00b20cca3058038c7a4c145124445888a11cac00d6750a2949d6152836124e95ffe4199484ad430acc41896a0affb0e7c4038293124d5fee20f95988caf166c66684290cad0dbe321836eaff30ef4459842f2e6a18643eb57f78c3210babc3c3bd247919e61ee97868c531d9c33c436f889e477401f836e85ab0b5431457f5ab8a28943b083630ed25fce3c487acafe349fc34a868b10cf1e24433536386b64d8abf7c66d23a1445e35d9116a33704dc8cd57df87ba16fcbef8508832f0eec03b8196afdb04e4bf441a78b7e567c0d357eba5b614d2bf4c06d00fe004a257c41d099e44e4257559d83260ddcac941478b3e051cacf91e32b395f9e1a386829eab0fac7aa525da4ba1402be4c1932aea0de41bb807100ca5f22bdfc72d00f2168cb7180f32f7d5f9608093db2a52077409d816eac47588caca80ff01e64d12a55c8312a0d45ce2df930309d6167c0be94ab22e6456c28881910ec60ddc1bf84231202068c028959ea95716fc27580fb021a4cb4a04959f0026110ca55532d8b7e13ac2cf817d034245d46e8959f070e4cb2bf1c20522f55cbe8e38dc52701529e1dd94a6ac4704dcac995952c460e041bb809922b65cbc0ee57dd8b7e4d140d097dd1ba15f862df850907ba46dcaac97df9b8a068abeec0652b3d5f6e1ef881f2ed95f66a049320afaf577c8e357d590620acc9d757d1826e040479456f591ba0a2cb7a537d89e6050407c937caf9f) (ReplayFast.packedGroup 6 0x58a633d867f179d4bb633d867f1a1d22461c08890a52f2134b1485630ac2628c9f04f1da52e14ba6f4c4c11e392c0e413866309b60adc3268de90d2a4bb45818474ae2f017402f8b30a18f431c4b98061137949e63fc97169ab7356c4f9518bb156287262ec3bd18b93eb693c8faca2831fdcc0040dd93fe03721b4c7f906d135b6403918a895f166c2574411900e1042316cd6d015e18b2379c6f322815fd6c2e984c8953203c254545d876a5172bf8c8232fe909961478264ac830f8cb2053518ffe4d42be7c39931315e8e1e49886af3b205cbe742d58f020b52b6ec3ad302d0bc6912820907b60a94bce83af05e1240630c89009d7f203c75f421b8f6a086a1b8c39b06e14936403924c8e2b164c38a415582b2055264dd1b119352f861e383cb07922f82ae9c2f5136551fe0e681bb14b1104e6fc8e951b7a425474144118cf65b72002c413082200128b9c54918412bbe105820d09011bf633f86fc95a35fc4bd1464d89b61932279d1730376073452c9173039a2a548b981cd159645cc0e698cb09e62bbc56881cf129216fc56d947f253a026404a8f2126420ddc03895d2a8ff58840a4947f2a1b2aac1a38aa0a8ff5bd45558aa115a62a1c3a482c7077601dca86947e95df1fdc401880912362bba279c5bf0f7213cac65d17331930734c63c1c7147d3db61cd8f6cb18b16fc275929d281202640639320adeb0e7cb7a532d87520a3c4935173a2e662f294ec59f0b7e4cb40388dd0a2e74a74c618ab1318a45cc2e1854d158163162a48e2aac4316fc9be962100e201949a2959f034158862df937d317e371cacf93452c414a7694e98bd956252ce0da8bfea53b1ee42df98c309e716948db95a329664a7403297dd2b3e3d742798307292e1e5429954b3a36e0efc2d298bd0e9a519c17a94b2b1872ac4c60c1c116d11dae2df946709d616743b5875f06ee3c140d158bf876e042c0c746fd851e1bf2c5ec5bf0f7253f42d291b72b460c1c7ae97dcb177352c33d8d4cb17328644e386b5143935b668b828d053635b2c5bc6b51c6162d6712829b1a296146c288e32aef75dec6b858519c3a242c68b529da53a6142ba8ca090d0226d2b10d17507065d446e84cf5ab8a1d942fa421388fe084a316c29d0c5a0a5c67a52cbac42626496558b3a7a227b2b8ad2992e291e3e3c796b2a37322c48dc824c9e3b28ac25f8a1084b7096c78e58b1838a28d2c2ac613061d510e1d7985504951f3e3e7869328850bc6178824aad03182cb4052ef8ac24bbac57c20b00ad4a5e94b853096fb2df42a38b9a98bb1dfc62e58ad8122361ac55cc2b01223622c54d8a30a6561561c184068e7f0e5439f92990a651f5e3eb98550f59629e0bb850d08e531763c4879918b962963fd8ce49cf71fec73d4cd78f12335a62ecc5d0fad3f967f2901cb1474ff429758339ffe059c7dc53b38bd24ecaa91c7af0bda4fde2f88664a28705847e7513fa7ee14d2876d0ed228244fc3719142a2831b74376914090d70604435543fa87e093a568c5850b062b42369c72f2a461b4a39aca95012229622efc7350bbd140e1ed83af092e140cc19892511ee1dec935583387b608249a58497001e60cac50c47508e2020421b589fb0ae11d28f4c56327c247a4297589d88e65a1c4a6824cacfb094430b824aa4934924b3e473f8aea1cfc1ca589b8122626a7d6c0131f5a015ac4dc6b5185562661d283a316e54ffe9ff8e34b12f118c8105893b126202c40188091d5562564048e94b127624c3fd87ff1c9d624e72888051ca54eb627593acb12316fc09b942cb10362045ff588f8526268ac46d2db24894f3621786192799622e33a875ab11313ac297804325c9621e1e583c517f5621614e9883852236129a8c4c926a15fbebf7811cb10302446b2554d8a6614bc09d88ca90cf55343c488668c4b1c9c312587fa80a093ac3ec81712355a7e09b85bf2d3d61ee407891ab0f31db43d45877884611cac3ac02902dd61ce014811aa3b7476c4b5894b01d2276ac26ca19097e28224c9d84d132561c63b687aeb0df17a421b586d88e211d4c35c661086d61a6338986780aa1202c32c29d05222f723f8c5eb0fe2618e77987f2916f0b642f881fe8a3322dc9738518a7c3158c9f058618cea17d2c2fc43708e551761c4945c8f231e443c785f4ad0f5a1cb3a8472b0bb13242608e6686171e543ce830ab0b71ea418087b0b0b357dc3534461a07a1184810579b87960f54bcd58578cba19842fa542d87ce50b2278c4f10a6558aeb158dc0a7c759d49f1850eb0ab1dfc62e584783f215f2433c4eb0eae219c2138550aea3159402b56aba5ce508c8d75343b07a4d0c08c4f2982763ca26d0ce271c3e22fc6d0562b9bfa3a1c84a8e98a43f0e0cb0f92789e5f16fc1f3917503460504ae54d5b8982387254fc919117e38aa2f1c2b32c550bd62f182f5153e2b360d78968953f611c17ac2f50bc65d42377c4eb0b36356a2f1ca9f1e5e5aac17a915d153e3cbcb0e8acd250e518441897d5097e49d490f92250f460a941ed86670fee24dc4c58549074a260c275859f0bc6143c02c840d0ddd3cbe17a9289153f2b3495f8a9f1e5e2a7cc23c2f513012a7e56692bf153d5d4e00995fb0f3a4af2797c1bb13e53ca60988012959b0bd47948acd1e5e611cc2a97d50ffe0a14ba958558b86072c0dc8ae90ffe))) (q (ReplayFast.packedGroup 6 0x19363d8833d06761964ae744438b563a3a0efc05f1596017c0e58a09036a077c02f8f3f1769051e413874c80bf017c3fb84432352051c326891b1006202c3ff8abc90072bb44018ab88c9b017c8d48147050a2b643ff8adc80bf051c668864d0886051c66891a90b7e4dac2e184e505ea252456c81cf00be071433f8ab1147e5ee4bf08ad30d5a2b6c83c94452fbe13ec850536b85ea2a1a9a9c93b039e2a0a8d4c44303be33440a391a9265b073c4a451a9927260845584d5b839627ca4f7c67f1c9d051e0e6814684b70e6c1cc89aa828f334422181df0382072c0a397f51ab660844b441478886077c79781cb0382334417a85c3028e13944b495a30d5a3e4481f41478886077c797800907ce16fc0d181cb19a2096cc10854d2eca051c4f7517389ca45126f4c5ad1c69334622185bf0542077a221c44314e530e630a86192f792f164c687ff13112c0e5e686811879110e22193ae954b34e433d8d36817702ec4fd4a5792ae01844bb4a3392c2017c5944443839a06d422147ab821a03ec37dc0970136004a368c6d11006202c61f46d1980e1ffc60545cd965223745b0444397fe077c1ed82ab0b9a0ec48eb8a690cce20c41b087a70f461becb8786ad036a45cc28d86d1184e58a42a68c0f08863fac8199051208e181c9a946fb85561bea3b5c9191e211bf610886c88df7082434346d18762454c61c81dc8cf32ea43ff8ba48b9b0704279c1b515f9077e279828503bd1526b0e81b90396295a0efc1df159607042e684f30b7e077c5bf97b90a92398a2e6c5cd03be2b2a2e6c1df036a3052209d7050372072c52841df83be13cc2098a950b7e07045a097b90a9235fa209c41303be2a52209c1b503be2f5a132c5c315d25f520efca730b9613cc0ef85cd0cf20994bf081cb08260bd45168a2b1bd226f4c5c932c882716fcbdc81492fc25884b154265afc21eac2d697e10396099417a8f91143212fc8b5898e84cb142404783dd0b7e068c0a097b90292587cbf0962103ba4d1405584132386009c0148f1f0d6a24b444182650a9a1524813936b1fd919e633c81b5185519e60da81df0cf21ffc5df46798b5a072c0da81df0cf20bd4bea976d12ed19e636881b50b9a13cca548679097e3c7c35a892d10821bf42a496e517951b460e581b503be1bec17a97d513161b444bb46fb8b5a06d42e684f30cf212fc78f86b5125624b444a88410dfa15240af81690df62f3c5e59279021e0e945e246fb87aa0ec4158930b00ee5c8ca448561238630bc5fa91e924f21dbc8d44679836a077c61345cd83be13cc33c8add09e6077ca36850907ba2c0c1d9867914661fdc2e687ff0ca21dac2038a472d362a9408b8adf0562031406480ef0df64192519c5ad19a20bd4519976d2d37291c0e2895099a313cc284808f07ba2b6478f892d110609946688a86a8db19e4b4d946d145d5a6e0d7867914b12c0e33c8add0b5a2b6456d8a3f075649e233cc1c1036a072c33c8b030a12023cb4d82f512de256c4b986b50ffe081414785ad22f55a6e0e08679172607040da8b032d36621c3ff8b20b10f16b45c78b312edb12fc669569b87ba3346158866696071524b728afe8cf3072c0e09799029219e44b082f512de256c4b98971079a1ad414795268cf3070433c8b9331a22e3c5c88b310da312fc35a932c8cf30f741d782b108020d845c985ad171e2e445a983a524f1077e27981df0da22a5433c97e1036a2f5a33ccb03146a06bc0e28a510cf224f2581c1c1036a1b4c33c8af48da3077c27986d116062a540da81cb12f227444e785bf02925ee43fd89c113924254bd089be96071b4cc58893c8da707040e5895c8da3077c27986d116061b4c54a4b03856e3342369c1b503be2eb2368ca95080707045a041df8da6077c17a969b3081096e0e081fb839625620efc4f310621b4c1d994851606077c15b976d29fa568c8db84030d2a4c2436885cb03f6096abb6c6792f311b4e27986d305ea5db4c5298d3310e52c43fd98aab1a7629427988312eda19440a486d305ea621ca588a330f6a081448583a911ba25544a0893f126a245c1ea82c702f2226ac67c9730ff625c2c52c4f32eda1b4c17a9887039607043698968aedb1b4cc5286d3275f06d40e589808da713cc41882b72eda3ab49d786d314e60704c6758d18ff62e42c67c54d16f15db6bb68a72b19b06bc52458cba8da2962bb6c4f310620adca3597992eda0e0c34386d30a9a3292c55ca4b038a255249cd75d127128ce49d81c51465629652c989983722522a58ca49038a254aa36c1af147d365e6cb8d9b100a36626cbc7fb0ffe365aa34c67f28d94a5e3408eaa9e2b06e44b94c5d897e2e3a426ce7d100a39fa397d76d070651ac343440388065b9415b95a71936568caac86590f12003c951872f119614d23d5c7ff31491a760488c288d0f0ec403b8f152962470a326c4c11291100e3b095c51e120d84a3587690e321e243d541df856e0ecc455869d0d0e1934a3488ab0eaa21342b085632dfe1a1c1d984032d6a3174106852f03be4a5aa2cc20528b11b4e26d86d2ae230f543db97109e4b3c94ba25755875e0ac4a444f25adca5d52369c6630c9a3c94369588787620f742df963b2f7258d494f97a103464a8c0c7585d945a23744de574980be5d22c26cc3d11ba2f32c0bc3ab074a2bdac00d78d0199) (q (ReplayFast.packedGroup 6 0x4143bec13702dd1b362648b8e8d7358d494f4225844a073cb8e89d92ac24de2112c1cf138e073cb8e822513b2071c0e7836300fa25a2112c1cf044a27622f9d2f5025a4e443b885c10f7605fc2d195fd0d7201542be84f50bda17c42f9877d093a1b32112c1cf2e3a0fbc1b1822526f24be4a9491892e861584aef952900b24be41c083eb26e228b44de975714221d0cb224225ae3a0d8c0e381cf2d0a5f446619379020254a48c480590ac245fc11291890ac245fc6618a1b13ca26d43f1cf11235a4ca2112d727141e5ca44d989e3040a4ca449491cb12320894af987e2afa35f444b45685839e071cafbd2f912d123ae1da836302fe0f8c16688eb2bea57dca2047818f025a1203ec1012a5201f4035934d02d9613e5118ee113cd5c760e7984eae1707340e7893ea42f135403d869f242e4322b7cd2c52d3b0084066565987420f4c113405382fe1eec1f5808d1b864e4402992f4a53b16d4094877306450b862c887b50742018494e88dd122e248444d884305c1034e26a807901a554661ee8f512a3252eab29c59b2df1246e1ee8831123554661bd946caa271c2ca628ccca53b1a04030965311b946ce26a971c84330f5c2da817b0f6a1f9c63f892904320dd285ed2c72a250bbe45f874901de0bba258d3050bd246ca257c12f2d390b7620e924308f612c4b2c84ae844f081433e87b5044e0b7410d951a85bf5cf494e42278f6a546416f90bd044d0b8e17188a4a70f0de49c340e586f2039281ec00b000e055a38ec0c92721014e029970a8e131c2438e808ca047408cc4b903ca047117c2329022b22340f422e902eb21f00a4219590d919a4c7c3b648a78012229ac85d32b08e95af61cf834d2d7957c680d81671f8949b606d926c9f7357c47dc551d80e65472628c5690ae23144ab55909a91a4b12c83c00702255036b9a940c95df2bbc2be5905827204bca7259038bd223dcad8590185623ce29edd59527b64d120f2d34d0ac615840d181a1070202640f29344a7870bdc9e158ff86ba07f2affd78d2bfd60dec1b844aabff022c8f095fea98b0b4c07b94c4b1ef080c13e4c8987c6211c0cf98f701a531f663e82c7191122461b086c787661b1c3b0889082bb406c0ae8fdcb1fb56640218470a61f0d749875537874e54daa8dc28f2a3563eeae68286b1f313ac78258f7827e3332a66c4cf299963d62d08146aa2707a4a8984b4b1e7133c0675227901e1d549135815869622a222dc39b08b55a7e1aa83e33029536eb4f9594911f0814145888f111621f4452822b29b63db2a37c2a7041251babb2c2a704125d926e3c077268a371c0998facb1e303fc0c858ef80ce3ca40ba48a9879622a2c76c2c7068e5bbac75c13702e91f5e1de87d6b1d31ad41499102b1cf55d408197cdaf9a05c2bb2cf512ec95af62c794d487cb0f94b5e43f587ee0fd486857f380b254a23ebd7f30fad63961b191808d27203c1de817f0d25638e42c9548b1c30d74be6817481eb03d40828012b1bf16dcbb058dd8b2e20b42ec547581ce51d251bc3a5075628dac6dc7f728ad63662cc94d6a9c31a04a7088dcaa034a8446e54e1a9c2247a22dc45b2a01635e5588a59036e2522a88c6b518fd116e22d8f6c9e3320c478c4369902e5442058c58f0cf60da40588556864f2054193545b8b76516ac6ac5930a25634ea72824eb1a30dec10795aeb10f621c22358bf876e50a407c98b183ba0652668ccd1033d468615391a0b1570a6414e893aa81b503412946a38d461f72c52d2d701a9621e5b79836afc35f8454a585594762acc0778a9ab06f18fc9738280b00711dc31c8470afc31ad456e578f90663ab2bb1c60b0d4e17bc3a8572d8c220c3aae0d43f07126152abbc8192aed35ee3c28a3c8823163c2084a259af235ec0958cee86170edc3dd83eb0b82289497a961f272254bca4695c12e5a5764029808d061653fa3e8c6070fa15c7e092812317e15bfe97a8847272204fc0ee98bf26895ba641386509cf71ffc73d56c58fee1942683c9e300b6341a779c20f00251a4ec1b83eb011a370c97a98031de65bf4afb44a9811a370c31e85c107661ee41ee817f2c221a4c2549837260a0834afb97bd2d8a5c7a77dcead1df5576e4b987ff12dd0c9e1ef8215064d4d56603880518114c861d69484a22f2e9c3fd8ba49e4304940918bee9e13211cb7480951e424c848f1837900e207740a294c491232244784472f85661cba316c293052228a228bc62d0a2d28961dd8077144922ae1498b3490235d8c59347eda22e204444e88ab0ac25bfc25487550fda1afc2fa53478b820facaed93909e27205c75893469cbf39bc74f4327afb60ec41ef817d0f762054a7e9559236e520c98b8b4f260a08e472f8395064e1cf277dc5c107d6587c97a939102fe1eec1d98f13262e014c77d4ebfaf1e2dca512d2f5272252349aa818e8d270ed44078761144a5bfc3498ebeaedb0ac4534576587ce51b2b91c09d0542211c7b985610ada04fc9cf93c6a6c724649b1570f83962872b82c3b1106252144f24aad87662ab2b4dc54303be330aa83d5071b2558ae8b4936aac3b3b846ab55cf85560f74104946caa0f5b946c5546d813a59347b9536b9dc22d6a668c3bf10461a24a3395a319a14d8e71988dd1a2d46a67708dda99a34a8caac491b813a200c7b9950706f65932401c2b726c5) (ReplayFast.packedGroup 6 0x471c02c88ee99eb298c0e08b0699c3293c0e5897691df081414788ef02552ba6574898899ab298c0e5898a957b1ad461348ff9302072c52c410f821e330a116c917123e226c43e82c52bca08b2405d69b1569043e405810f11d600f40ef97f10f9a23fc67088ff157a06ec0ef97f12e765f9417a81cf2a52262c4bb805929c123fe0ef87cd2fe24ffc5ff93e703be5fc4bf282f511fd2af670e81bb18292a468ec8f1c937f01dc17a49a986ae5a92405c80b007a06bc0dd84fb16d122f60488a1a901700f427d8809ae722ffa3e6d5c5102e1e14bce81ef0d7633d42fa865f0f511b462c28587160d18062c3858115fd043e01e810f0f9a180472181bb18651806405860103be1b443fb876124f606ec0d78b708da30d8c3fb86d1117a2022300d7290c02202ec4a8e3090134d544048c3c8f9b202c716880510161f340ef89a91c66077c1b187ff10161fdc3b089bf24f606bc5ba49a986c61fdc9aa86d1117b1d8445e47cdae521804402880b1c65043e087803d184606ec716410f807a043c71881bb184d1a26b308a1889f75684548410f91d600f408784fb0376077c34487cd2fca5ce23e6c7cd0526170c17a82bf09ca1ab487781cf1f211a2614986892e711f3625f8c148d13077c1b18761137e02ac2e197e50f9a0afc05484e52fea43c4844989b317113ee0dd8a91038e568457e410f91d600f45ff868903be06e44d4810f2fca4f9a087c1df05ea56344d789f11f2227ec15f85170d5a043ca948101097e42644fa805909f651124d4c1af157a26a45b44af5aebe1eba55ec2f503be0d8c1e98761137e06e44d789f12eda27f2344c03d0d122ffa548d28725f25632344c1b9035e1a244f949c18cfa0ea4a8849bf901e22f24d4d5612b42077a475cd4f044b089401e8bd7035e2d04369c3632ee5196e1d68363020260c48e183812835104e08097cd2a51100e8c48567020205f41af83ad07b20b3466a8231277d08966a7803d152a5a6c20995a1036a070457a40398072196a0f2d5a1148901f65938299168d00f6112807d007a100c6a781e52d3e26cc6b283dd1fe612cc4ff91651b2e0ac45a08d811b0a33c46ab8d872de23622201c22500fa00f46a784031aca486c6618ff313fe5e8455e88eb0da607144e689cf13a227044e29329235a3ae2369c9471681100e4e381c525f22d0201ec07d007a353cbab8a952b42100a01ec07d007a26fc0e58a90807b3bec91b807d2c2e5d5c54a98f51b2e072c4e6803d13524574369403db1ea273c4e8812b122e45a436983ad2b2200f4661973f9dc22702b0bd6dd1df548de77d97a100fa353a01ec03d2b753bee03e82251ac9169e97a812d0b820facb0f93910f7605fcbc2881b24820d944ff92372e3661a42d396169d732014b314731902a3bea35fc81f056e17046e1840909aa3ae435f881f24821e7c398470989aa1c22b8ad73d019d592e0bf9709077610548bf961f2c96487cb8a818f072a53fca1385ed093a2332af0d34d02e933f602e805b19f93e9e3dd817f2a3e0834c0e430ba54660f47d341fb80225b4a03ecc7700fa07ecc4b830aaa4f0dbc99a94fea74f03d4ba5430b80fa07ec7f981fb00fa08942e083eb2bc25cfa0fdc07d044a07ecb6e8ab12dba4e9c18598c0a74f5b74b1098c083f707ecb6e807ca68f07145c441fb80fa17041f5817f27224bd4b0f93472d8607ec0a993a7076e4e6a0fdc1df2b764e6a03ec22503f601f4a9383dd22ca0ac490d95d7198614ec6605851a436330abefc3d516e22cac5b387ff2edb0a3cc895729b1261684b9456c5ad8a38b2a93d52731ca5b1629d8e2aaa4f26cc716407d844a07ec03e96c5038a486c661853b2a4e267ab74c53b14255b160fd822500fa599e0e289f280fb01f44a3921b2e3a549e1af9180957b5e841ee82bd22c9251e1af977280fb2da408094290ac20edc1b1807d2bc20e04b3348ffb0a227ca0fdc225323207ec47f96c5163223fca84969b15ba5424b4d88ed15b654241ee83612f425db4c29892912322b2c46e8a8691ff2ac4b4d8689ab422da20fdc22532321a24b7481fa8d1307ec6ad8a3b12862af42d2977d0d1219dc9a88ab883f707ec5588d5b03f70f741b081fb11fe0f5451f97a114d20a24bef895312a21ad478f95271252251c48c915d025624eabefd7df15962b6cc138ad8afbf457456d8a8715b23a2633e935091ff0eb42e18a4b260623fc74441fb875a5a6c0fd93032fbe330c0e5853f14253a267449591afbe077a01ec3dd06a600f4ac8591d9e3e2e3ac8dc96f12e204ac4ad57df8b464e04bef8194b2330704539583f9bb605247165645838a60fa47fc5432c891c2603c872d1eaa00a406b870911fd645e1e08052a94f0e7c4934225844a31da6e3d4a726165c2407985651b8d57b604c80952bda478432b9344b22b5a6c55059138b5a1ad433f95248ed71dac494589786c60fac2e093912c3e0254be8c0f502ed5d5eb4d8a94ae531fdc3a6989298bb31745bf572785262c82b7fc5ad17250c2eb7f830a91570a2c4554d4985160a4c6a4441f899e02649a28ccd083d5c765c5853b17115a16b4d8a30ac8b14ec570536ba6d62e2a9b8c20b26dd08969b88224abe7071c5c95371a6e207940e38b18a6e307349b898c92606077c56a93db8a762b4a9b8d5a1319107968c4952900e201940f249b3a7b6)))) (q (q (ReplayFast.packedGroup 6 0x8943f18b8f038a28623f1ccc30256245c8b4853b309e07145cd8ee116b91b1e77089e4844b14ec59981c5136d040636395d709665b7416d9503020208941d384130fc62efc2d5812b122e45a412e8bc28fc714ec5e546c7928e1b1a3ebc3a922e11b1e2098d96874f251c16d83a7007a2ba44ff8b91038a286a1d3d6dd06be104c16d86c72a06224425995d7044a04045e78c3d160e310489385ab040a0a3c1d383d52eda4f4435a8ca522f630744948177099e023c42780e72ae11b1e1af86c71d7113ee59b81c51375104e0da81bb08262ac436981bb035e2da4209d6dd037606d43eb8ab1255a4c0c0cc87d709f6202c0dd92f926aa104cbf293bf1a32387c71e8ddd0fc638da9dfd2ad0fae4d54bf281bb26fb14ec7165355837606e44f952f9a60606ec0dc89fd1c7e5f9495cc53b1c8d4ab60dd81af16d21f5e0da81b905b60eb41b087d70dde54ac4a4523783be476629d8cc28faf251c3eb421585b60f7c98b881506be085437794830e05202e0dd81b5033222448ec84fb2ac24c0c0ef8ab30a76202a8ecc89103764f9a8acd84d183544be6a0981b1a85445ec5d8d3088270d5420950b9985a14ec6194ff3b0ae1eba7ccc53b18413e0614b8c4c85f35d2417c8bc69ea746b4bc94f2b804a532a78ac03b2cad3bee0ff8280871359341bd964d07120332779c2c304fd39ee161934a898b1d642624303813e0284be84255860609526dac7af0cb610da683ce291dc237622e6c5cd16b1338602e8d0697a345a49944a5d94b614ec52e4bc5841e025c23e806900ad2ece26780d501ae026c6664b99899e490a579d1590d912bae2d186b1278d0d4613681f51f310d067c083510681110e2d6844295d30d846da44c58eca1314362808c959b42e428f912e94f347d49954a55886e11c2506c77b27e91bf604e83e7153a09f431a86fc92df5d7cae144c58eca1d643ca896e88c311842628ad8937f3bcc9a543898712506a4add33b12b60a024dcc9951dc2269a4b7c6c529fd256e13e892511ee18fc9dc484d813a0f9c0bf82a704120ed47a9807b2b4a3caa402c0432a4d069e1f3937d2b1e572cb2f81a68ddf040401e86ef035e150c518851b0fff170c9818a788ff757640c747358a76252a377c543149919e6a3f8a548cb717b42f487928aaf1cd44a4422d985a04ac5e5410f821e06d40d78a42821f29740e08b008203017c087803d184606d40d78ad5128e2e2a02fc10f11d600f433c848300be155c37784b3037206bc241805f2c7e0bd450681010cb6633a080c1af037225a4506848300be0404a948059075a120c02f835f2c7e06bc0dc82f50ff61edc1e9817b0ffe08b44da47ff8372286a3fdc3d302f63c544de81012a52081402c8af28ddf120c02f84b30906017cb1f835f0b060eb4475803d05ea28345668eb915d21ed41ea87fb109a05e40e283ab12ee5cc410280610ffe24822abc48300be0d7c2ab86ef0906017c95c87d7835e2c62377c557037206bc1e9817b0906017c1af83ad05ea0a143779561020254a457580590fae28ac51489b90f6e08b23ebc1b915d60bd42418f910b5e12fc3eb88ef131d1f5e4dd916b14591bbeaed896f12b65db44b9422d840a08b22abcc270906017c1af86ef137e0eb42ab82b108020f7c95c87f715e21f5c8ec96628faf1f5c61446ef8fae120c02f835f0aae4ae41d68285308620145cc86ef079a0f549998bfa97332f345e78bd10756259e2d692788ddf05e4c218583040a01841d386ef309a30f449087b50fff210c5d9822c8ddf5db44778c408aaf0bd42ab82851df61bbc5e287ff038a2c22377cefb097e20140e292ad12ee334c4c6455785ea120c02f85832ac254a44b38059050a1bbc61e8c41131658a42ab422d845a2372579ca2d30ba1ed4116c3a90d0208b2574cb09038a2632566c2f50906196c02f4a0d89065fc402f49bfa46e0bd24b3c7f706be5584b0a98428faf120c3eb805e909b255c579890b160d20165798b09160a0f54bb646ef8dde25dc47789888ddf242c5e6982717a119e608788eb15d23fcc0d781b90cf21bbc40284b312cd2016a9489bf0cb51bbe0dc81af096657da33cc1b9035e0d7c37787f72a7210241ef8679100a213415888908cf34be4c7a86788ddf06e40d782850dde2c5c1af956125722832377c1af06be4be456686ef17320ac46708ca50a8e2c6a5ccd2f90fae1bbc5cc81af26aa2e3a566d2f903722b32506ca0d141e259cae997f311dd213673d884c900b28343ff8a108cf319e44029116a6ab2e445c989c116614ae6080952900ca01c4794816c9fe72ba40878ff303be5424bca523785621022878d85315b9426614692b89fe706d4c4c4ae9821e23ac01e8ae921323fcc5da47d786be209c3b087d711213fce25992f906be0a1437798f5308643c4158807b2796338433b8ca5224e309c7f9853923b3245c8b48f1f178543c6c7a8285308643c2893c547185d43c6c7a8285157a30a461583d5210a24a448c8c2702562f2284cc2f5050a42644bf8bc7183e071457d88ed0cb630747448c1aa1334be46cb5089a7f217d27f9c54715fd3bee89389889d73262c0e28b069b2f2bf40e28980957b2af46154ce182ee133cade80d519ab37140ba4ae9821e23ac01e8ae928d60adc47f4ae983be2ba4a84979895d3077cc7a85c305ea177466a8ae919c2) (q (ReplayFast.packedGroup 6 0x7f401e97bf082a1a842a08de68d431a842a08e108d431a842a089468d430e6414588a92be519e61cc88a8882b05b40fe803d2f7e359420a81c7164d13b63af94cd083a133cc0186a109d910565e581c7168d07f61508f73178a15ac099812d2ca505b6452867902da1ce420a87052bba2b045999785179e37cc0fe8e2b068e223a0fec1fd13912ccebb48e849583229433c816d0e725da420a87052bba5cacbc28eb115822f3c6f98e2b074a0f141a38b33039e26da599c68129aa073c5994bcf9416073c70f4ac19442073c71e48a58e0a030c6dc4761868e5bd239cc67902da0fac2e0961f25ea04b49c8934501fe07748e187052ed21ce4742876102ee0d14447ce2b2dea34ca3b0c67902da10543828e628e7319e459f87051afd171642285c48e0b1d840b645f3839e368a20ad7bf01ca17ca0fec1cf1acd05b6382867902da10540fe9639039e38aa382c41503fa284a0b6c4150cf203940fe84171986030c382972b1d0e223c6dc83a502da1ce40e788a51c5660846f98ee1125224643e496a91cdd22960728cb4911f07f420a867901861c14742473983fa105433c80e501861c147438417198626dc5058a211e22245c8b4816d309d1c1607283e702fe1ee4aac85a52dc20efc07995af041e0e5439c8705293510560fe888f082a2b04452853b198619e4aca959306ee56b42b1814924365e6c01e85ad25a21dbc3f28929123222fc50d81cf1c65229633c81fd082a53d4aca91d882db04d41ae88a501fe05b252ec35d2dbd10560fe86790b4603948ec95952b265b0c1bb81952fd200fc09b921b31d653dc15c972520210396b7180e5025a608c9a640e587ce5f140d180f3082a15ac072488f83fa476490d888f194122968bf81353055223e0e78a1c83fb19e4b1188a51a663a0433c888f114a2f3c0fe8b3f007a5efc1d08c631d0e31d452e891698eb0f5463a976d1e223a7c2598e3c98eb5cac70f8e71096604acbe34c63911e22944ff8e2a979f2cfc6bf48a5911e19e459f803d2c46110cbdf853b114a2f3c7478891117e245c8b493d11c5a12cc74548919c8a224473b4bcfac4627fc716488f8cf231d469981fd167e00f4bdf9623111e37fc6c58e6d068e2f3cb7a8e9a911f07f459f803d2f7e318c4478df305160e641a388a91d465bd4739488f967e07f401e9559236e039c02c888f1be531d6626867903fa2cfc01e96230a7622945e78df505165bdc7464bcf967e07f401e96232ab246dc0738059111e37d2452cb3f2c463602447c20505160e641a3888f1eda0bac45287432396581ca4b476b8ed63b82169c2eb1aad07f659f917f108e0f8c1ae856103fa0de416998b097970e6414c8d891152355a59fc2a11ee602742b0856d026604b40ee939f31e2004a599c299143d2c7e90d8e34961727fc5c84ae993fe286a560c41723b12afe0618b52953b08141e682e094bb45a47708df2919b0a2c454c347115122466c98d4307aa12ccbb68ea49113030c6dd477187422cfc5b38b5905160d1c92947618ee247623a6c3c1102e014a39ac95f039e2d3233cc6791982486c8ec4711826a05d237ed3d11d2919e658c81c7192917161a38f6c8a9b233444444df9bb638b4209d7112c3109561458b0a80fb0e64bcb8b9300fa0754498884507f20d1c58841d5b23a2d0203ed72700f9069e0d381cb036a260a0d3ca5b0372252a061c5c50202030c12a81a72d364aac08080c304aa069cb4d8948834f4e6c98182db0dde4a1c2e181a719862adc0e681cf0e69030e12a810108261534b4d867905b6095437782a10ac202747b989a107ce0754157854d2d3604042e184df19a262fc78a804301aa1c4438684db018631d453744df84aa1534b4d81012d0a071c55841d584aa15340ef969b0202104c2e181d5148a4c0c52e41d584aa1534b4d82db0dde04040ea972308c3632455841d584aa1534b4d810115620b6c12a86ef1ee615340ef952f291a0a842b0969b1f06268408085c331920edc98193c7032a01040218461106e075426f80cb30d9137e02180411e2a1bf447b985e83ab1ab406184df03aa2afc8a2446185b61bbc1508561134263241db8195260602741f385c32f565df411e91ef050e2a7410880cb1dfa118423a8ac080eb01d4c79454d84aa0404ad098c931850c7e2a685411569095616d831f112200f47b9813306c609545e297d0871339140958e4284ab0c7c44882db007a09541f38f73013a0abc09681331ea20e2408289be87130f9c7b9809d055e0d8c7a8838884ab170c18f889105b600f43a683631ee604b409982a10ade3d4404e89a107ce564c0bf8101106e05dc08280f5041e09543d693a30c8a57523a6c3631ee604cc15085611ea202744d0874d0ec25df4411823d23de59b40ff8b7a928f2cb40e38d1291231b4c44848ff987a12fc60e489188260404404480ba07a5e348f8808a8fff30240e38b068fc74ee433a431f8da6575c18f43a7820a05da18fc10105b6563401e83e72b26330c29d934713ea071c4b54225844a25cc0e389fc844b07140e78b7482030b6c08086ef15d20892181c31f1dc108960808225075a0c0cac887fe86070404c20422585b6040437783ad044a0d84a9542258202104c47f4101875a0b6c1af83a702020f7401e959322ca540c6968b1f2dba575c11291890ac20c0cb1d42259986) (ReplayFast.packedGroup 6 0x8148b48d690fce12cc30244159c4235dc2598ed71ce90dce0bc8d451cf22a746ca431b84aa05b4be48583038e1a8212ac07d063600f41d2858506e63b8449489190f920f4416382550f82105446e844309662a92221c31b007a01f41b98ee11252095416383d1082a1f049b1441580fa1ed401e83a502da5f240f68919082a05e41ba87c1088612cc51282051a4d110e68a96d51ac510563e084151d7e2374b5484b3166910565978b67025612cc5c14373863600f412a807d03da05b4be48b9306e612cc7358d3b00c23a5c4778d8886e705e46918e29153a35c218ec20505c10c6e18e825503fa38d212ac31300fa1f040f6816d2f920fbc1cf831b007a0dcc77088a9125224c40e38919108a105412a8810882b1dc45974373868e071c59c8b872dea2d2a18dc16d062601f42c281ed2f92030c1f382a11ee6027418e856b0ac204cc0968415038e0f141cf87c116aa2ce45c38ba728d20d1c14c94d4840f565404c809523c21df203ec1ed02da0c6c276820706e6125403e87050dfa110c1ea976d0e8a12cc6f18ad11bbd01f60e3807c892b13b468786851a1501f6103816d0636125427697c916be2d842e28ad100f90dce2768dfc840f13b418d8d0903da0c6c1b9820702f2146c0b684ed038e1bf401e87050e720f54bb687450966137a3a2ce0b2dca378239ccd5f2dca3552382cdd913fe37ba37ec4ed03fa376a103c16d09da5f24594820716c25b945ab420782da5f241f7855b007a13b41038b3a8ab75f247a88b5a86e70c6c0b697c909da383c5b196e5128d0c6e0b6855b06360dcc45296e50d0a346a1b9c1c702da5f24598431b83da156c18d85ad092a0b1c1e8816d07420dcc0bc81c70d42110c76b971112521f943b7967711225b9493f8e42888713dc37e921b2b2613acb4484431add1bf6a838d688d433cfc0fe8e2c86e7156c0b697c906e6223cb728b6d0d0b564c275968908870ddca3343738ab60c6c24a83a1058e05b4be483470b8a110c7b688a322d20dcc3b781d524fe2e422e2d7c90b05110ebe4817f168a110c5a445839e7e2e2a24ac03d1e7e222218dc55b02da05fc18d8d450886353218dc16d0ab6160c2e2831b092a12cc7238ad11ca517160b6855b038e160ebe4817f17422ea4221c5bf2b2604dc275853125a25a243dc859d06ee110c2be455b82da5f242c18257007a156c2e28685038e345c1ee93cf1a711a1659b96e516560e6412a88a88b8b156c77089290f6e05b4be4858304ae00f416383cd07425b5446681790b8a12cc5b988230a8217245b284db1edd17160b697c90b060f3412b803d058e156c77089290f6e5b540bc83a1119a07b458597de8ab734ec0b697c90b061714560849584ae00f41d082c7079a07b40e3849507ba4f3c74c44958b0e05e47148e5100c219fc25f95372a3621fc2ad84948b8b5f245c9458386360c74586831b038e0c746b283dd279e361a18ec5c5058e3b8449588951252213c3b983d102da07b41508f73013a2cfc2b6811f0266235418e834503fa05dcb8d80e7041e015c02c8c931626160c1d181888b8b030c01e8b3f03fa2d4c0e38da289db0d74388431b82da0c6c6cd96e529f235c40e38b4a882b0abc06695ff001226fa18dcb3f172622ac0fec2ab2a3107b6061816d09da07b418d8df50d0a5efc061816d03fa00f427681ed06363a3c20a84b31a6a17140e38e2c8b8b4dac5b685c51261105634297bf018605b40fe803d09da10540f6831b1d1e0f543029085125234d448c9711025605e45ce468582da0c6c0f681fd1b010c6e35084cf0e0907b6061816d09da10540fe803d2f7e1bf439c8b1f096607b4684820796b605e428d81c709bd07b625986d507aa0e942c287b509060b1c3b98ee1125224ac48c88950f921f1c3a38745164e2cc40bc8375040e1a14472883903da0c6c1a38c46964f3b84494971102f223345b44b1f963e05b406184ed190d2c7e0b697bf018607f42768415007a0e9437e8739163e05e42c28ee112522464b8891830f921d0c33b94cd0a82312258fc51b0b0a4dac49489190f921f1c33b8743299a2e3c095854116591ce60b681fd2f7e2d0439c84b3038e359239cc16d2f7e030c0fe84ed082a00f41d286fd168258742c289291232460c3e487430cee53346c2867d0a8233b237ec7390dfa2b0625988aa928f071c6f248ab838e38d237ec0c302da13b46fe816d018613b420a86fd03fa00f439c8d3b079a0b1c0bc83a50f6a081444d891702563a5a39cd7bf17251bf60b681fd1b1113b62cd917f2b2e211c09a856d012a544ca6290bd00264784b6044438c865fba20ad7bf02da030c0fe803d082a110c27684b309aa4b2c3828e330dfa071c5cf4705ab2656541c095ec8dfb1bf40e38b37119a2d8237ec1c7175113b60b68415088607f401e97bf09da1c1439c85ad0dfa24a44478179114a5c44702921b1bc522966a1921b1a41223e5b9921b173d1ce658f8e8e8e0b030c9648d491d3216b437e8931108a494c1a381c716c113b60b681fd082a110c01e97bf09da37ec7708929172205e4b888d3889db105474c444383fa361a20ac16d03fa00f4bdf96e52f5213b420a86a10c0a36042218b5f038e377a221c443058e1c147238d1b16da390c1d081791dad1c161e68399068e3a3c8428931038e211445592528d4313aca6d441582da))) (q (ReplayFast.packedGroup 6 0x11c4bc140bb8176089c0d78b888177089c38280bb099a030c1b282850c0205dc0ba811f0262046c01081af164216045928b230256270448b916d188a023c06682ab16811806266930f050a0d942d7817b076654ac0d78b2107422c9458892811619089e03e8c2100fa2efc03e84cd0e0a0a1439c80bb261e151c65286c302622f0c38880ef02f2089c1558bb3178221545da42278c020e845e08bb1175a36b41e8828f044d1ce638881790e0a02ec26683b3074201f41b28285261e54ac5e1979117622eb41638ed7177d1c4603e8af08e0b1c140d7971c8e0b01f47cc8bba8dfb2c0429d8afe8d8b322c1e9820524aa22fa357cc1d188216b435746c386ca05d235cc3652a551abe2418c4111fe30f46698bde8d4327d40dc8c00899b133464a46858d0227ba2f9c35d02e917361a38bb08b8b5954aac45bf878a5e922d3c67d1cfd16761ae98e68b0733fc45f8d328ab71294288454d86ee5a5a266c1bb093b01f45db449598561f9c221cabd17ad08b6061812b0f8e08b43a48be888430f5c1e98d70883305d4209c0db02350dbe09794c483d3060c0f4431d80fa2f22173d4532bc654da16bc0c319fd09de0618dbc84ab57240dd81c715ed07f60dd880882db06bc40440bb80fa030c5f381af16a501f605d816d03fa01f440f8dc306ca0b9a03ec0bb03fa01f412a85c309ca5fd440d904483fb02ec1f585c100fa05b413b939303f909de05d816d04ee040cbd89575004a0c7213bc0bb1d6205b405d919b04aa01f42e184e5082605b4061836f078202ec66184190142027c8f083eb0f7605fc0bb95992c4a108c210827700260b5c362431d8a2a0c74b3f94fe883301f42a0896486df05b403e80bb04aa170c36184e52fea0dba209d39101750dbe1f5919b0ebe4bcc4078cc306f202346e19691244e1b141b7861529322b340b58514863b59fc20c4305abf2477a173c49d102e52620f4c59b0afa11f4b2940bb817661440f4816d0176330cace984a83d30c140b680bb00fa330cace81e92e8a030c96585bf026e4b943b7831d0b5a564c1e18a1b0fca24a448c97510f9107a60b680bb00fa330c27581370b7e0c1406185c30b3a2b443af91a309ca5fd4287810701ee07a4c488fe9007a0afc28b90f521e63d8c17390ce863b02ec0b68443063a21d490d81c517410c7603e80bb198605b4ace8224860b05b405d8cc30b3605fc2df813709d614c497288670f7e11ec98940bb863a125405d80c302da21d42f9810314ba073c6ed810302de047c163889f068a05da05dc49502da0c74081887500fa030c05d89ab135e29740b7854d135902ee24a8413063a02ec18244c1858e0d1c44f40bb82da53e403e974303260ddc081957510ea030c52e84c101761334264856b13ca068c2a6c2c7068e48e205dc9f101764a844f044cdaaea040c3318a5d03260dec1cb83770a36264c26686b9253e61dc53c828911522652266c19306f60e5c1bb887529f245d40cf856b259e1d0c26682892c9a5c92266c3cb11521abc4f544c98206167c96785110ec6280a260c9d713be1dac4e94495863a05b42218875039e38d2221c07d1439104e0b695fd063b1724209831d038a1302209c07d09920224182816d063a05e40e2844307ba5b941b294a310620ab4b16803d06f2269cc7f849508260184340907b0e3e41fa209c9e308262712221c31d038a110a1b9c1c5038e275218ec16d09920c1403e85c3063a5b947928b25164615044cc83dd29460ab41b288312c5a0de4c7f83972f6a1d0c1b987c6899305b4182807d0b8615044cc841d099a198c23b44c180fa26d224ac9eb0826273a182c07d02da170c12a830529f221d43568837092a139426484c1039e347a260c6ad099215342609145039e1a04727454d839e3892264c4c9228a073c2a68d150cf634822a6c4c9228a19fc2649145039e19f47134495860a05b443a85c329f220dc12a807d143201f40b694f91f221ab42e18a09097e45ca182c495038a01f412a97f50b8613940fe83dd279e1ab40448f9120f20c1424a44fba18e284224acb8f04aa07f41ee93cf00fa0d9424a871116b5137eb8b8b7e892b2e4c55f8ee11252246424a8b2f2d5213ea24ac91902562e42221c07d308909560b695fd04a9105645181d5a2d207545c9431d80fa61244b4431bad1a0bdc8ef4255963201f40e2899c83fb01f4ba041ed820e10a428a407d80fa4e4404a89a102da081cbe480c30b8607b497a812d07d61704b0f95dd27221eec0bf85a72e3607f412a83c10a9a589212ac80f011a547c335969083fb1fbc3a641ed80fa4bd49c88095269a0fac2e0961f02da47840968ccd085200b48f0971b1a4a145203ec4150636095403e81ed02da081cbe484ed1bda381c6858b5f0b5a07f418e4415863605b410397c9038e2e2a18dc41500fa0c6c01e83a50b5609540f684ed088612546f5831d1a0a33ac25992791a190c7601e83a5063a12cc6ab92791bf10c760bc979b063a355224ac1c70829110e6888df11ac2018447781c71c1a12cc6f2441580fa09540f6816d0f825f242768b630b9a0dceb15891686370c6c0fecf5104aa07f40e38dda863709542ad816c84ab05b410381ed00fa095418d803d2f922e2c1b985ad074a10546958cf324f2350425981c71a3510561e885ad02f200f41d282c7038e105446e82e1122e) (q (ReplayFast.packedGroup 6 0x93a02fc18f00fa2c648f2807700be0ad406b84db194a1c7c0ea41ef8f0a55340f741d58a8e38aa0c7c07d00be0ad458c807701ae06ec8f284db1b8e32942a38c2082db1a7c864872f00f609e202fc07d02da063c5c7816d00fa017c0c7c2b11d7a0d9453483830d0d017e0fe818f00be0b6c03e816d075e0ac4a5d980d03aa09542d78237074a49e45c94255960e2c24c0b8966846f063c5c841fd80fa05b40c7805f05b60d941d782b1297660340ea81fd172216141d28b930d6a31fc33b93cb00f62c5a0fec2b1160e1b4457d8b09302e01ec78f93cb295e24a20eac1d51681017e5a9807d02da0ebc0ea82b106ca10041c0805f276a5c720eac07d257e05b20c7c07d320205b60b681fd046e075464e807d295201dc75e946f26160eec0c780f31b4638746b283d30b5e15942b0856300fa4794b848e33074a5aa493c891722da38ac71a854726fa32943c285332bf6047cab68fac83ab07545ff823783fa01f403b83bb031e039c8f28ebd295207540dd823704aa30f461688bf0e9214ec48e8c33111a0bac9878df884ab01f4a5480771d7a51bc8f283bb031e039c11b81bb04aa0c1418d930f18450c6e14983c7037630a45f997e718410c160dd8f9884ab2f645ef88bf0e9214ec48e8bdb111a4c3c1758bd2846f06ec5f341fd96d207f40eac07d1b8e2da403e8dc7171e01f46e381d52bba5d9424e82370d262e445a084111246211414985bf16b508de03e8dc702da2c5a0eac07d1b8e2e3c03e97651b8e05b411b82550822075448b425580fa371c5bf423780fa371cb7f816d18ba5d9424e8237040e13b412a8b4105262e4c47986790cee5e1c5b0423780fa5d946e3849d073208dc2768255026e05d41a28b410526105492942559b022d7c92d8ba0846f01f46e39765093a13b429d8b4317362d74149867883d307a4b29416d80fa45745b4807d22ba07f4241807d22ba05b403d817f093a095416d939125ea0facaee8095269a08dc5b4807d22ba1274bb287cf171d08de083842903da00b4182831b046d1f3e5a0829317125bdc5ad43038ee60c0a3b8c0af19c10e8e156891a85df0e8c177476ba82250323b1c80131d102c63fc80b08d271fb4349474d8b1636b2343c2b10d0d1d1ebbc977a8c03001c30045bf873216fa3a2d30315d51ce61d8959084630004118472fa42e46ca38fc8310e5d10861e4842080bf146c02f471186fa3142377c2db0ddd01be03793708e0b0564b4d4503854a140a362c7b90f9d128625092b68d5f0ef4b5a46a58ac247a232bc7f929d518060058656899b134c75a401b80361f4212acb69171e01f4bb2816d093a0e942e48255040e13b45a0829317262e2c4548b5a84ab05b43e085c3106e01f424e976509da1804267904482db09540e38e1d038e38cc0e3816d00fa1a4c03e86a500f622cc8ce85c310e21e8c35798eb1c2a151cbbb4255899a2dfc5c8825503762da212ac07d04aa2bf403e86a500f60ef48d088b3233a48f440787a309da1abc300c601171d1abe0bb98f302ea036c20f460196fa1abcc8e8931108a1b142a38b650c02379a362cb6b0c022d72357cb430a8e2cf2300c399052616fa12ac49d04a9133603e82db093a22149b48b7303761ffa24ed765007902d623880b508ed01f624e81af099a01f443a8b188b0345f4009431d8682329216bc4cd2dca01f616b807d1a650b5e03e831d0b020b5c25984cc8b0724642c142d785ae01f418e8581837226d216bc07d1a6e01f418e85810d5e16bc16b84cd06ca0ec4a9586012a121b1469c83a524f233c2362cd2f10ae33ba357c07d0b0213344a78d3a8c0313341b283b12a5654244a7882729fa4f3c79c867707860a2462a8c591886312c35a95248b0301f418e81af16610c7618e807d893a01f40dc899c897f01644778978879f20aca7e83651df2198cad394930c861c7c23a43a9af4e20ac61c842e84ef28cc5ac422d9d7206e40d78970844f089c4bd81c515ed089e0dc81af12bd01f626684b300f902ee66a817680fb08b4741807d099a02ec4a7822d2c1a0d94a8482272e560ec4a958581074218043828e86845b02ec2668365044e0ec4a95894f00fa030c29d822d07521edc1e7817b07ae09dc1d08e8b261e37e41638ce5117e515448b43cf818601f426680bb129e0ec41b2952b044e14ec11683a90b5a1edc0bb80ff01e6039ca8486ad2e562fa485c86af18362f748ac83a1257a4c3c340820507aa245c0328df922d247141638dad0fca158c2b0889b062e2a4479943a9987e3a9c6e98eab1b3205ec98783a10f6a1b12116c53b017613341b29509044e5cac1d8952b129e0ea4116817b0b5e0f3c1eb84bf261e1c444e08c608e230e846358ed72eda0b1c6f744bf8176089c26695092e5614ec4a783b106ca54ac1d4822d079e0e841f788913036181463f43cf82f60e842668365076254ac4a78e990f6a04ac48b84bf261e323c63683cf28b112fe266894f1d1d08b626680bb2a12253c1d883652a56089c1d483a12e5601f4357822d122e45a46158f1f17ad0ea603e80c303b223ac1d485af1b8217248b543a991d60a3c3578be517da0ea425f94ea8e0b0f5c38289c11afd1c16738976d1b191806b0686af182e30c493c8bd88b03030c0ec8db11b9223ac25f916a844f13341b295091e7255648db97ab2caa032c0ba813b0086) (ReplayFast.packedGroup 6 0xf7c349822c835f014c2798815021e172c2e184a905ae0d3c4a797f5035d0d3e02984a90d0e28bc0dc893485af13cc40a83b3021e172c79a923105ae17740548f870aae0d3c84844a989e6172c02f8327147d06be27280a90aae4242029c2db09e620541d9810f050a06bc4ff87310952014a0d7c1c109e60f7c0d793cf14991a1e4c384f2846b370c98b8c7925ea4e4402996fd0f324e3c11a97bc8bbb13cc40a85cb0b8622cc16b85dc89e71afc38286872a1213cc3f6828517151fb60e086be89e71afc38286872a12056408783df0f76146c0e0853f09e6170440d9611011a547c33894210b362c6a279c6bf03821c14343950909e51a1e35f81cb0ffe00f42e086bf02b21bbc08783df10360a14bc296111fde490466186870ede07044b083cd024a4584449891932360ebc3f647ffa75e1afa3f6c5c11f4d1afe53994b90d7d1fae2e5805f14311afe35f97850d7e172c03e87eb146a071449e8101050a2a5a3f5c5cb00fa030c35f87cf146e00f43f587ed0b9601f449c47eb8b9601f40878a47038a1faa3f6c101147e05e43f6828515151fb62e581010f6a04ac10289172d722b540a48aaa8fd72544080828515c51f3e2e5807d15b5069e2e5807d065e1f3c0d38a4f14c224dc477890b00b2471c2a441a78b9601f419787cf037224ecbea88ef00b2471c8a99237034d1f3eb478a628e074aa449e432f8b960cba35fc81b021e0f7c2e586bf0762101c19782bc8d7f172c03e98ca865f5424200410f821e1f3cbed881f0fd60cbcba6410f8b96043c38186bf08011c0e08787cf1e25043e3e782850b961c0c069810e8e071f3c38147eb8b96102c06147cf8b96102c03e4787adca1ac406e4771a6da0af22aec3a1051a1572368c6d111311d061ae947a8b5b16ac2d68ae68e3f22dc1ca46af8bbe196c3d842b38566404c1c186ae8da3004464d46bb86ba51043d846b9917a273a273d13909cd1a4ea5b82bc845b1c0c9e7822c8d0f24f40e0895c84ef1dc413b42a9855246ba0f0d2c703c20642284c17f0a123cf411a97008b5f0d0464844c99266241a259c3ed278512761ed82ab28c610241bd835b28d911862b5874087a31bbc1e881b517cd0f463778aa087471e1cc668cf4864746440e081cd16e1094681e841281d3615407481c11699067e2248ff7007e067a076d34d034103a607480ed16d5080e224816d807e0332097c12f26f5051626495748203017c080803d1542100442680c28203100402f814502025f0c9ed4101828a2684080853b00be2b4a080c4010b3604040a283eb0b821eec069851b00be2ac40b69643028905b6a10847b1036547a0a2c40100be0514a848ab10a76017c0b68ad300be051420082a10ada01e45cc854114dd05b61d18145080214ec45d837722ba5424069851b00be1c7c36884b9099e067c08f816d04062a24784849c840716142a0829919621f5a0b6cadf1e1216ba0a2c10107460e943e087b505b6034c2d5840100be11840bc853b040602741508f730ad6158412882f105561a1cb7c814502da2a1c1918aaa82db1614200805f15c215040b64323a54204aa0b6cf052cb61d0c5428f530965051606987c10802017c0b68145099e150456142519ee6047c04e83e715722bb456f82ab028a2abc16383d11dc21dcc191892903d663dc1ba41458d0e0aac150856d0ac23dcc5e28847291204fc0a2837b199a10a47a091b50969080e1d1810108c205e41d2858501a6100402f869315622b7454a90f11252246409587c9150e19dc1d782b12eaa01ec1288aab04064a3a349c0d300be2b62230c05f147d0e8e200805f0d72118402f853b0fd65b9453a416d813a0aac644410180be631a069c69306d2034c200805f036a07340e0816d0b0a0404a8495a117c50406200805f0b86291457b81010ddd05b60b695092abe1fb20b6c5c30f0e5e9c52240d388020da401e816d0186034c34981cd03820e8c5a643698ffe100435d87092fb601e4349853f09aa146c02f81b5039a1cb4600881706d205447908bef069256ac85a46bb8ffe1a4c35d840100be06d40e08af10d7e1f0416d8817242e1f3a3ffc6930a7e10040da81cd0ffe54245ff84012a121354715880380f25c523ffc6930382017c2e187ff10062c44a328a7e8fff1a4c3f7c1c1039a2da23f6c1b5039a30223c3c1b519e91aee3498401039a1aeca8488b91c651aee0e081cd08022c4cbd38b228d1b557c2004369902e57bc1b4878722ae1aeca6f875727761a323f5c05f15b5034e157809d01a50bc602f8ab08203040403d82f08fcb030c55047d180be51fa3e7d91715f11cbe52d81bb15651c7e200807900be14ec06786d1ae7a2b4a35cd55f15b5118602f84608d3f29240e38aba87cb17041f2469380be29ca343d7552b9d16be5718ab915da13046fc4547956a071c52144b395523b84564449d951e2a2c54184c11501105651a81c71525100602f870514e50c6e377803d14a5017e0fe807d056260341d794bb00be06bc36580e7185607f4259807d056260341d794bb1e721ae4221979106ca10041e1805f0b0e1f9c4948c291232213c1d58539031219dc02c93ca860b0a4c62f42798bbe4fdc3b64237846e38aa12ad8b71c6908de3a68dda83fb32540e3805e83ab62dc6b2418f8fd6553203bd39125ea4f1404c8095025a4d34a7283410056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d20dcc15306e6054c06e81fb0372172c03e915d23ca017c17a8cc304b214ec60b42598372172c03e91e500a60acc6188bd9304e529461641fb8b92172c03e8153294a172c03e915d23ca017c17a8cc303f614ec50541fb8b9601f48f2815300be037417a8cc30b56014c0fd88eb0566287c511898313b619ec93c86b507aa100ca4a836b13ce4a7412c87e88567172c03e805f05ea47620fdc5cb00be01f417a8cc30b56014c1d2853b143e288c93c89c882a72da42e5807d23ca017c19140dd8b960acc05781cb01ba054c0fd94b1062e2dca0fdc2b301ba054cbae80dd0b9601f478b835e82a7054c26281530b9601f4a528e3282a702bc0a982f102a64a6a06ec2b301ba2e440fd84c583962b6a0fdc0af0b9601f48f282f5198614ec74240dd8566072c1af80dd147e27fc0dc80af0b9601f417a96e50df903761af82b303f6133c8db80af098a01b406e9288898b172c26280c3236e02bcbb888f0898b13144139460898b169479880af039606e41328a511dee4d421afc2b316d2072c55880af0b9601f48f2832385ea5b12159c1fb09e60c8c5c881fb09e60c8c2e585572f4e20ac3828401126a01f4159835f0bc50c9e1bb81a28647131427285dd30420cbc2ee830b1986172c01e8323064e254a2eec32f0b96262c0da895300fa21d417a91d91441139671984c58b9606bc26284e48b83172cb13807c89e713cc5c884f30aae25a4a828b8f03f6014c0558b410b961ad4413905a8aaf13cc2e5896300be630a279c4f30aae0cbc50d45579c6613ce0d784e5099e13cc2ab87870e09155e0d784cf129113ce26781af2e9913960d789f2898b602c415807d0da107ee0298e99098a06e40e580af00a607ec1128a4b13fe2c220fdc4c503fa06e40e580af00a6133c53280dd2dca23b40fd44c580a6139426284e500a606bc59244e580a628b44b989fd099e255438281b50f0e2632267c5cb29da01f2262ce53065e2ea2258cf3f15451276413849c89530a5c6a5447d934e0a74673441f8a82375a1c4c3891a3510561d8981e87cb208c36843d180a64ae471f43738b964afc03e436994b23cfc56a434f868e1d32193d4652e090c8e2e58317a94a01f2185d21b0e710bc641386d0853f014c743423587ba168c1d891c72702236c185420180a62b720fec0531c6907963828053037225520a9c5cb119e01f2074cb9300a703a43dd85cb03fa030c029817f0b820fac01e92f52722234c4d095e91142572c17a815306c61314af3405383fa014c2e585c30402017c0f284008403172c0fe80c3076a014c2e182f5053e0bc466182010376073c29d89828403170c14f85cb01860bd466183b505e208d20fec0e903fa08044d0803c8403172c0fe805f01d208040dd81cd14a508062e581fd00be03a40298be3036a2a6a0fec0e900a6172c10081fd062e01f4b8585cb01d2014c10081fd062e01f44ea81cb15350c5e074803d22ba589cc8a41fd81d2014c0fe420186e61cd20fec1fd13aa06e45f141fd8376073c4bd410f93d610444f140e981d2043c02987ee81d3043c02987bb0b960c9c0bf85c107d64e440fe939b08020a8408084150a8e1e14c3e95c730f6052419182010d3e0c5c07481c7052628e4b7b8a4081d303a45534317a40611ec98e863f25b903a61638a3b0d3e0b6c2e580e91566045cc8687492cf242ac18b909683fb014c2e581fd021e4de402985cb03fa599c029810f16d10c9e08780532e750b5e4c5869d17bd077ec5686b880df01bc02696c8821f172c08781df00be100403c81cd0e5a06bc8ae82d70b820a8497a870902024e447aa80db00522b543c295c70962107cafc93c50a5d0b5e08785cb0fa2077a116c5cb00be100429d85410e5e0b7465241df821e014c2e582d70b820facbb4822d039e0734789895312a21614193894b1e8e0eec9a981df0256248c42285bf12820f943598f870fad0c9e4a985cb117e248c422853b19860bd40a481df0b7e250218fc297053a2f32178c193250d0b5eb99810f85b6172c087805f080201e42d182d70b7a1e1418f82f12ed20a8497a939130fa571c8ae872d028212c4904841f096a4f1498e431f8f0a16f40be87bb09d6480c297847b08fa6224a9891e30c7e5cdc41d42f1821e014ca5982f085af172c087840100be014c2e182d72f862ada16bc5cb021e100403c805f00a60b5cac5832722ba0b7418f8ca485bb133c16e43278b96014c1b48e2c85e3172c17842d78b96043c02f805305ae06d4601853b18010b5ebac872e821f014c2e582d70b7a0bd4087807d250e0facbb492f52722587c0a4832702825fa41a784eb2fb10d3e2e5807d2536250c4fa909513c10b5e02982d7045a4a6c4f9432793f6072c55d42d780a6330c2e5928700fa479411ac53b0d4108b61f585c105b61eec2e5807d2c4e592a113d88113e5085610a8a1f052e34fa10ac29d053226da0efd8ab12a20a5c54641af8b961a32087c5cb03be0bd403e40538b96043c200950900a6268402f9798821f014cc0c81af042a1c140e081cb021e25a210ac5cb00fa06bcbc28938835f014c2e5881b28c201f4ba6410fa722168cb9792f480a7172c029803d021e017c1e8410f80a600f42798815021e085463c8771044d014e279881507be1c441d982db046a014c27981af036a08b41938af0845b13cc63c87c1021e) (ReplayFast.packedGroup 6 0x1fa46fd412b8d6a3a52093c005020320cc04e40fd800a021c4d240e9807a285a002c053000a034c0748e331052243a074c03d00a6001406988b91c95034e8ae8517057e013e3ef80a901560754113908c800b014c0698e330fbe0b6c2d283bf29f246dcaac8005298656bc0278049905253f4345927b0c260efc3dc817d2b4e1d5432c86bb00e9001601e955901ce46dc02c85a50b621edc6028e2313ee35ac71c817b07ae02442748589104649eca7e8899113a1d0c33b80491a3a0e841468205283e08ac16582c910ee21ec8b688810abe231c0ce909908f2140409386b70009034e029809d1c6646dcaac80f3104a53f411c855924f6568c1df87b90fbe0b6c0be89f3094e1d547688075015262041ae858100d6145c0ea908c80eb509cbc4405380a601d44a78e99013a20b4bb3407d9d2e28742638e6080eb00f403e803d00a60efc03a8e4d285e4574036983b13fa1d1c6058d7101220afc061c0a9015609548464075aab60272029c0750186014c3fb807507623f340be87b924f653f48db955905ee08e41ca83df010e602406e4087a9da3952029c05301a601d40438e99007a54ec74940878762146c0be87b9236e5564ad1882b29ea5dc4b34808724f63f34027815705ee0e541ef918b185637f4094908281bb00f467140d381a6102cc058e9881a738cc01e94c30d223932029c05300ea3954061c94f1d31027601e8cc480fb392c7b58e5280eb38d47b5806f807a38ba029c03d00a602a403794ed1d2654ec74c406f807a38bc6b298811c6638d47188813052a4db4847405380de53b4029406f807a27dc02fcf6b13f9014e01e8a2d2a76289a01ec03d038e07340298a3f00de172c02f840100a600f40e681bb2b4201d418d84b114a501d602f806f00a600f40e681bb06d2017c2e5840100fa01d48ae806f00a600f40e68a9515aa2a1c14582df02922b4cb7b8aaa80fb014ca3f803c80eb017c0d78053007a073456d406f8b96017c2008053007a07341f785c301a6040452281af00f24574116405f807a07349968053807a172c02f83ef2e82172c02f803d039e01f417a8a1523ca5ba201ec053323200f2029c0530b9601f4a52807480a7172c03e80dd007a07142e5805f138e172c02f803d038a268c04e80e90b96017c07e805300fa0d9401e81c505ea2854061853b0b863c7c49489190a72460c33b8743133e07b403795e081fb172c01e81c500be271c01e81c50fd6014c2e5807d007a071402f82f5142a030c2d583ab24f2266a029c03d038a014c2e5805f143903a62e5803d038a017c03e82f5142a030c29d85ab0756161c0c280530b8608944e189f913ea3c7c93c8541125227c44b2884f1232107429c91830cee1d0c27394752959027604e803c818700f40619645038206142e580e901fa3cfc0808547093a2b9207ec5c3148a54141d140e9807a030cb2281c101d203f409587cf07ba172c0e081010dde10043dc83b30b42209c55688af0cce5eb43ec84050be21e642848a768257172c2008f3514f903f601e81c101862ac2074c1852f31037695f8074818700f403a85cb013a071402f8ae8813b172c02f818524c501d601e85cb00be599a01ecb1901d2037401e8075076252ac0da809d06164e6204ec09d036a0c2c661853b0402030c53a841514f604ac48b8bd114d5030e8ae8a66813b172c04e87e524ea2a8204ec32f036a3e1c1858cc307620f6c0be85cb05b60e9429d809d15a6167cbdc98d12b5e56b42b7937f072a54bc1989057050e0a2453d952d14e102761d8817d00a60a94a448503014203f453a4075807a06e412c8f3f1c5a172c0fd870522ba030c6d181fb0e0a457412c8079037200f479f82a10ada1cb40d38f7301b602742e5853f28ca01d47848b99083d01d62e580c301d204642a080751c25069e02983d10a822e6470d403d81d203742e581fd034e29cc0e581b5061600f466181e528ca0cbcb8241e583fa03a40298a73065e5c3a0daca73039606d41978980834f069c1858cc30a86069c01e83a506160f7419786ef03ca45748e385a3046a5f5c02c856b04ca2a5466185850b96614c49489190f8e1d0c2a0850f083a25145428e89158909960298a9915da23bc54741e5834e1bbc1008a95065e0c2c66185ab15b20a7c56541a7865e09940d38705036a072c8ae91c7097e25da0d3c32f04ca1bbc3e080530e06069c17a915d0b5a15240f2829f816249e41d2893e83cb014c0f28a6483fb03742e581b9007a096420081fb03fa034c26a88031c564254c1f41fd83f607f412c81b901ba35942e4803d0b960f5420098b7210a24a448c88bf00a602ac2e187c1106e37a48ae914702a663142a1838884b3356c0fdc0e9156106e607498bc82a7346471d8eb31acd03a62e5807d02a64afc0a985cb00fa03740dc8259294a1b3458681fb05662c6c59085cb00fa0a7c2c2805f05ea330c01e85ab01d20e9416d83dd02fe0ebc2e180b10d6a0a5412e93510a8224a44968677123221043e386ff0e86192c1b294bb0f5e2c5c92b95d10b361074a568551096a1cf466e41fb83f60a7a12cc1b904b10a7eba782598b96017c4b441b982a6172c02f80dd00fa0bd466191e522ba06e42e0803d0a76284c0fd8e630b96017c03e82f5198652942e5825912522464b548e8284b30a7c7419329016235620fdc13506b2)) (q (ReplayFast.packedGroup 6 0x147a7948701a61d248f68f6b0fee22fc48b891d22d222340e080e705a635547708d7082a702742cc80051e9e521c28d81b90376054c0e591ed300e1fdc28b81c102063a1c33c8df2839b39bc33e867b1a51072e0a981bb0a360014069809d037216647a7948723da601c3fb8517117e5bdc48b8df922d247cc6fe41538376146c00280d3013a06e42cc8f4f23da601c3fb935d0972072c0e081031c7e16c40a941cb813a166400291ed0fee601c0dd851b01a606e47a785bb1a2e14f40e591e71c21072e0558517057e1f043568e1d12161a04c5c90fe838f4dd40d181c586ee56b20e0c5990b7648fcc16915a8377001404e82db00d506e640e81b881a7001416d80d30376521c7a785992f5e47b47b5980700d6357c6b787f71b36145c33c41bb807a360c069c0d3000a0274a438f4f0b325ebc8f68f6b0fee38cc1488e990cf237ea035d35d0b32601c8f68f4f0b760eec760885323ca5c2403581bb001e04cc076921f007e05d43d382c1313906ee8ae84e283734bd409683eb27221eec2cc85bb02fa577cab9957500aa15f439d982509e904a633f845a81a700f400280d3139e5ebc4e540d3800a03a42cc980701a603a42cc8005290e5ebc8f68f6b13d618b43fb86791459034e00280e91e9e5ebc4fd4005800a2eda051cc170a7a303202fc8070ffa30fa029c03d17790016094805f00a6001441792c3094e176c2b584d102890016002805f00a606dc7b580a3100e1ff451540a38252001402f805323ca0fbc15f8517020648fc0db8f6b0f82146c05180d3143a19e44f240d38206034c91f40a38d5a3e44bb880a32cd2422c0cd90af030b055c0b8c35d02ed034e1ae80d28253017c0db805f000a04a4074818502e2271a0c2c7f7100e1ff42ed8a231456135c29e8a0682e303a40948a1302e24b0c29e8a0082e3001445f891722d2017c1e485b307de05c428b8683143205ec9e89659137905c645f891d111a245c8b487490b320f242d983bb1d825c248ad800d001e039c1758171068a1604c598df882e3623c3414129807a3dac50b40b18d0630c202fc0050f820b6c28d805f016204a41d888752a7620d47e69339252a0d9439286ae825302c402f8127905e4b0c25385db0ad613440a28e2b01bb14f465240b1807a017c002806f076220c4a51894f290a0a2406e8bbd01d2061401e8091016237da069c36f2fda05c2061c58b0e92121c244925d06d902c61e9817b074a1ed409482c70ee655243f4885910ba216c1ba8883112a097c131405f98c2017c04e80050162030c43a80d3024e2f34616828d040a1d249868c1b1066466429e8c10824f034ca9d83b1000a5d8441983652a8a16a476883c3157a30ac12e87f91252443c7c294151791034e5df915d2a7600141d297610b5230ac93c8bb4818702c404e8005074a301c7b58c0b0b62034c93c8bfc8163017c04e80050f6a05ec04883d301620ec443a94312a76016499c976110660d941448ed11f9a02a409380c31bf20b1caa488592daa34da061c1b51d0e1d242c580c31a7506d635a87f92125049e1d88fcd28be039ca9d887507a602442d9817b042e4574a48845102ea047c0ce885910be246449781271bf23a0c1638919118a222c1d284e90e92162c41e836d0a020bb424293e8824f097474383a50e92230c65f40c3840a5972058c05f013a00147b580b1057e145c04880c2816338c48ae91e50b660b6c71a87c1016209743fc91ad1b4103f633e867b1a29017e04e800500be25f44bc898910ea54ec4c1898d0b6209743fc85e680bf0274002805f139a270c1d888752a7627244e887f9117e20cc48b8fcd22d25cfa02fc5b302f6027400283a500be0ec4a18953b00b24ce4419929505123f3425c80fd143a62e44da820527ba27a43fc887881fb54ec8ae8a1d1412195c50c405f813a00141d2805f13f249e406989f0800b03f409381b5000a20bc96184a70bb6304c2b584d1028a14f46174005800a06dc0da812701fa20bc96184a70bb628142b584d1028a14f451041b5824e03f400283ef05b63dac41491b72ab253f411c8048824f0014074803d184903f600280fd024e069e0db8bc0824f269407ec00507de0efc07e8185285e3dac6c489c7024e2f74c328801104a129ca7e8ed10ab2110c8814127836e271a07ec3bf0b4a00141f7809d285e03f409387df0b62069c148882529fa19dc2ac81af094e3b440548abd2cc242320d7c8f30ec612e476885d8834f03f41df942f07de262441284a729fa3b442ac8762824f001404e80fd077e50bc1f7812705222094a7e8f6b0ab2129c76880a92316110c84641279ed6263207ec3bf285e0fbc0db80fd104a53f42ac84a71da21d8c50c40fdaab20efca1787b907de05f407e882524f653f47b584b281fb0efc7778a1c80a700f40db8a16800b014c00280fd024e361c029800501fa049c0d38c29076220d47e683d50f6e05ec0ef94a51bf60b1caa496d71a71069e01e83b1144e30ec048817b294a351c4188fcd1c125c44c714127905653f40939809030b00f46334127aab20ec44158fcd24f60bdc3dc817d236e53f411c83950786602401e882b29fa19dc8db97a730160ec416d8fcd00b221d43db80e9079e333c65c8c7d18a632ac2c484bd0ab903f600280871b0e00140438bc101fa014c0028087076202440938fcd0256) (q (ReplayFast.packedGroup 6 0x4cc3a681b7186104ce6fc8e01053a1a0a097c1c1025e043e0db831f0cf101f604e8599000a01f4c6888250fee015c7b581a7036a0b0c099800502ee05d407f80f303da0f2c28d810f02ae1acc78a41e58b7658c20a9c1e5039504ce28d8005013a015c7b5817702ea03fc07981f50266054a0fac15703db572c7ba41cb93da28ac51189bd068e0f143a4924c836b38d4051ce33235246b405141a7832655d4ad483772cd24a7c73d412f836e2fe2087c5b10fce24a448c80d3117e073408781b71859043e1cc829d291e19e464240d3834e070205cc1b71879028e0da8da080fb02748f280b92c1e16641dd915b01ce214c02c8ec1000a45e441287f700ae3dac0ba804301a60e64bd1807d051207b433c8df903ea323405194cf0c960c72051c1b717e101f6bd18399023e3c54359807d0b621f9c494892b12322254b4c8df9021e0a740d3948f190901f603e80a281a7027476081750086479405c960f104a1fdc02b8f6b1c6a265c0978289193e0e942d7864b1926163ca678df91c761d24069412f813a3b0401d80050412015cb268f1507861acc09741c193d663b44c540a3873207040dc80a31bf20d3c75040a387320a7449381b7014507065038a11145a28ac92f8a22825f02748f288250fee3dac71a85b10fce24a448c8da1025e06d645f96a91c7504be70c853d1c7902e604e970923ca3b0402b8f6b0a3605d402181b50382198452a851b013a3dac02b91e52e123b040ba8043036a07043258005104a0eec020968701720a2401d859922b6039c429800f041245e43fb817d0b9e04bc1e181cb03da19e40fa81fb836e2fca0fac9eb13ce264c34141ed83ca073e4f68993145a1d3451141cb800a0eec760817501720a2471983a5132e3274a678e1c838336d423941b58f42629a097c28727462494a0588f705b25b343bd8ff28173082412696cf1e29015e1ae81b5013a02e4253856d0bb60d742cc800500ae4574aab9199058604bc0bb81751b8a522c9b9957d096906e651681b71881015e04e80b9094e15b41ae800507c2521c7b58599039663440dc82c3038248fca1780ff01e60de42c08057011e073c0f68ed3058607840a983cb034e07d485f90d520e23d2410d81b7175507d60db831e83db0b0c3568f91134e0fd410041cf9da638d40e7876f067a047c0fd41cf83ea38d20e0c35d07c259a493e966b04fa249447b876d039e1eb20dcc00507c253bc161959a817302e41ae81b5820605da05fc1b7176d02e604e882506ba521c2cc80050a3605f405c915d2dc602fc161812f24c205dc0ba81391b8a4724a6e87f7006207b2097c35d1ed606e40fe81c106f650ba05fc09d017245740da88250fee0d7400283e1290e132c097820f00da4dbca17808f06f20b0c05f8200842b06dc5dc4201934a25d40e68a13047650d20e6c929123222fc4cf40b9813a2094a438f6b0b32001405c84e3039a634416181fd2e064a7c05f899c83fb0d741f0827d0506249447b94490eda1ebc0e7c33702e907360e7809c817306d404e835d000a521c7b585990a3605f40e598d1017248fca1780ff01e60de41cb837f0b024ac416181cd011e47244ce81fd017d07d664f8bff1dca07d449441fd904a1fdc1f085cf0afa1cec27a833d0e6e047c3d7864b03f6069c0fe81b7184d07f614e81b7299e30520fdce3317fe311442c81f59232368445f88dd1a3107361f0805704fa0a0c33881f70d9102e604e8599000a0d740e598d1104a1ab40da85b10fee0f84a438f6b0a3605f4bb8966924fa0b0cb35827d12b61acc492940b11ee49ac27a87bf0afa173c0fa81fb07961f9c4948919034e22fc0e68215211602e487741fb83f605dc07f843708de192c0fe83a517fe31fc100858b1c75080663f93310b1e62d20fecc091c9e348414d933083f707ec0e688bf122e45a4a998c072c522ff20fdce4f1a4219fc71341f58b62265c1e587e7125224644cf88bf143507b62e79141267a1ceca9184f483cb06dc5e141c1afd203cc0bb41b987c207d498a92b0825f5b8c8f385810ad603cc09741b5813a521c7b581539856269c0db8e34810f310472981b7145901ae1ca9427116e24945bd404fac7a1382002c005013a558c6a78049813a558c002851b1ed601240358f4f076250c4a2f954510664a5499c836501e60f6490a80a9009e276404394a509a25542043cbe7012206d46de406b809202742cc9563000a013c2d8808723da601c035935d0fee145c25c815303720704afe8dbd0b62097447989290cfa160a0e0c3d50f820764a4a8d01121636ca0dcc3d519f2369433e949482a727544ee89ab0cfa23ca043c153013a558c0028087035f06dc5f34087aac6368a027c09d1ed6558c0028dc080930274ab18005009236fc2cc97ad3012021a024c09d2ac6001402497af1b7d01260a9809d1ed61664ab1800500920eec42981cf22b607041dd859902fa1ee4412846929fa08e403a4049837216c40a9809d2ac600140e08f6b0b32558c4129559236e53f433b82390092145c15f804f035e06dc5f441cf86ba072e8be8ec083832fac0db8da68377209468141b982a602747b59563000a2fb40db8da882a70274ab1800513b1034e95087c6800b0b6c002809d290e3d3c2cc815301a647b47b5980700d61fdc28b81c10206359c6c786791ab1034e0a9809d0b32) (ReplayFast.packedGroup 6 0x6bc09785db09b2134c25c8133035a305433f8be7181e511c610412f97162de429e8b888253064c58c8129034e06e40978dd5188213b4a2792d91c1e366c73f834705ce018433f8ea308b61fdcbcf412f825e4b645e1412f900e23444918845123e21f433e85910532071409785bf183e13b46f841c597da36dca2795371aa506e60d68b18834f05e41cd94bf1d56374c3da81ad187e13b4a2792d92f2e38346cc8e7d058e0a2c10280610d02507a094c1931632069c40081b9035a07146e68c3509da513c96c8e051b2639dc1a380610251071640083cb0b2219f46b688d1184636ec27692d9068e04bc6f641b9835a06e440082991b7e19e461484ed1bf506e640085910cfa234448b916923e63b840dc812f03764b645db41bb9aea513c60a41b997ce13b46ce41a7a97e069c7528dcb0ffa06b461984ed289e4b647018d910ec239d20d3c1ad297e069ca278c26834f06b4a5f8e95297e1ff40dc81a725b2309a0d3c7fd297e069c5ee8d7909da54046ae41a78ffa0f2c0bc820505c2069a0dcd4bf17d213b496c8d9f2a0236ca0c9cb19032606e4bd781ad184506e674781b5037206b40e288011b763a346118d811d0213b4149982883730e742c981ad037606e40e2d44f184506e6a5f8605037106ee96c8c22837306e425c8e8d1b025ff473241b9a50a175461a8c1917b616a493c41b5a97e3a2a0c9cb19032606e4bd781bb0b2e20942ed84d30bae15ac26c81af0b525ebc0e281b483973fdc224972102dd071640084b9077a5fe48e8867711e607141539887035a320460741c5835a2f5a0dcc1b9199506ee0d68c2a8373064c58c82a303722004276944f038206ec6fd88010cf20a4c63541c1a3e658720ddd2d9289e20044948919082206ec182867883774b642768c8483730a8c1ce8dbf25b2513c2d88d4f24f236ba0dac1ad1791017e2c880ef09d2017a0d7c75f287a5a420d3d4bf1975064ea5f8cc682a72c64099d4bf2b1104be4908843123e21f414c839b00c25c640c482e506e1049e01f9334818703bc27488bf122e24842af884301865142087cc2d035a2e5a05cc69b2c264bbcb6594de814704bc0028cc3024e16dc2cc85d70fee63647b580bf00fa096c4ec80b90146034c8f385192f46072c4f28133068e0b1c4c48a1f0d061d342c582890a2e086407386b3247e15348ad40b9824e16640028cc325a63dacc6c807d021e02fc4ec812f0b6e175c3fb80e509c602e498797a3143204ce14c8a132fce2792097c10f017e286a093c03d017e285a087c0bf007a001466185a51ece285a069c005198616dc2d185d72b2a04dcac984172d860ddc069942e8147040c05140bf817e3252072c005198656540e29592817f0014661809d0b6e16642eb807d017e565409b9593082e5b0c1bb942f2b5a034ebf4803f29ee55a205cc07d000a330c0be95eb032655d49d5842306fe48a448040b1820657acaba93ab1e56028eb71816f26ee01b47944087816e3eca03ec00519864574b84809d0b6e16649698ec10bae0034007882f2ea6138a02fc74924b9015ea6885f4800b1b4c002809d2a8e015c02f800501ca01f46d1405f813a015c2cc805f010e601c03e408780ae017c043809d0b320014c6880a3036e2f9c8f681e501fe05dc16187a702a5028e02b89d8810f0274002917900ae01f60d789d880bf368c02bc09d000a551c02b805f013a20bcb0284a70ad6176c26881450b32601c03e80dd042901f606e899e80bf02740938057813a3dac2cc805700fa47b425385db0ad6017c8ae95570162028c04380b90ffa07b205cc0b9025d02c62cc81030ab655d2051ce351c66376c0dd81b480bf027403e859923da015c002805f31a207f404e805700fa017c0fa80a30b3247b47b58087034e034c08781c080bf028c03e809d0b3252448f680571ed60eec76091e522b6039c099805f0162069e3fe80b9900202e451440b180be034c0d381c1068e07ea02fc0b10372017c40381b7145502c6bd181cf037237f423e80b0814701f404e859923da015c00281cd31a2028c0fec1932aea0ddcb3482c32dd5028e04e805700fa07340fa8f6b014507d600291b729fa53bca7a9669047a0b0c77d41cd80fa0274a4880571ed63b048f28133014738d40518e3303771fe471841338b3206ecbd5844480fb027403e81332aea166408181cd0f4605da0e6c9150a2a15ac25285d48267027403e915d000a039441287f700ae3dac09981cd03db07b4087c10f03f507b600280e513ca0b1c1a396ef1301073604e8f6b00ae1fdc412800500fa03948ae81331c66376c0dacee1153e24a2099ce352f4606e40e58dfd01620a7425440b1868e06dc058407d80ae02742cc800500fa1e8c09998d1058606d408181932aea14541bb9669004a4a7c9a541b5813a01f43d38599000a04ccc6882c302a60d1441287f700ae3dac0f681b501a6070408781cc836b02747b580570fee20940da41ed810e32820a9c0050a3616ec1f38f7503460794b538a7902d611cc012923e810f054c043413380fa0d1404e88250fee015c2cc800522f20eec8f2915b01ce069c09941cdaf4637e414e8683036e2fd20e0c1cd1371069e05180d3034e07ec0db86790e9a0a7461641a7839a1b1a099c09d0b320eec8ad80e723ca00148bc807d068a20943fb80571ed638d4bd181cf0372)))) (q (q (ReplayFast.packedGroup 6 0xee47274147813a0c6c2cc81471d290c6e5d28597028d06660d98e310246146c0d88a1902b2066499081510f82399c1b08409056234dc35686811fb508362dc838304120834c319424862f111ca40863f14790c2eab18a7285cf2094a3342e187625ffa11dc2e1046a209c11d42e19066209472742c7a26e1bb489941bb83760272103d7c9040e239c03b41bb837651e436a81bb194a513c9e283eb0b760cdc40c87f32a3e176c2f5842f25c60d02147cf5b0b761664b2a80ff268a37420ddcca503760234bd792d91996332465986b509765ff20ddcc95005b499c0dd830b2f1e00b2112d73530fd00b601692e9252a0324a38402d8376516c90d92e9012a5eec1328117044a488c94a80c7286600b2112c1bb2436099436a945b022e08943568a7325d202341639411280a4a540648155051e31242a58c4e851f0a3c83142c7844a1b5435681bb24364ba404a97bb04ca045c1638833252a1ec406387a91a4a00b2163c1bb2436099408b944f0daa474c05592e91fce4774419929501920d0465880eb2152426c37890a283773f9c046944f0b761b540dd88210aa63c8c58e951f1eee18f42f5967b066e19942178651100a09941a08ca718922c5465182e718e506eea2786d501564ba4047822504ca0234419865128b63ddc75681bb05c20c5c1638d270d6a16c414797e30ff239a218bc6b50b622cc414797e30ff22e42163c6b50daa1ab41638aa522a21fe469c42c78cfe0b1a170ce87172639ac69d82e71b810b1e147806121fe031483e41bb8daa1ab40558605058e06ec5d08e791b9e3a7442a8d44858f3a6c5cf8e771a860b9c6e641bbb03648ba046c08d28b6513c6bf808d044a0c5c7bb86d51d5a1ab4a2782c705c20994974819906361fe45a081bb19e24a5403080c720fd0c6e04683171d5a3ddc1638265289e0c6c328831f065e474c5a28cf310aa3542197cb4b19ee21546a9431f9afa474c6bb431790660232163d44f011a361c112c3dd25d216ecbd980c931b90236a27832f1afe16ec04684d3230d02360468a73058e0c5c198944f0b7606641a788011b0206ec1128d870822245c8b481c11e120c7a1a7d44f1b110c5e18b85bb066d0cf62dd9272866f2064a264317865e0c5a198d44f1aca02341978a73289e0cc40df8d7f289e63145a04331a5aa35fa197c08d14e60cbc163944f063d0cbe18d832f0292513c2cc96210662636c6ab8d87212a353a198c5991ecd0cbea278d808647134c91d431f837e2d0218dc08d0a7e29ca185c59509a64b4a163d44f1ac90236046944f1b124b641859487289e355ca27831b063e3594400832f1b02588c4d98b411a9e0d1c163967906450cbea27831b063e35944009487038224a448c841106475ebc6c3431fa43659cc1328d811b0e2d042d887f901860bdc6a7431ba89e4b6418b8593040e5f24a2d938b11ce01dc6b24317a89e35fa046c08d289e59ec6b9430b833206ea046c08d033220647bb81ba811b0234a2785bb103251346bf408d8906114436a97af289e13dc2078d870cf62064046951f0bd619ac2179024860b26bc26e8d1e85ef20cc32842f58cf6349a029c1bd00a6099409740538362014a178c351050d00f61ed83ad059a28341844019803200f2133c26706690bbe8b7853885db0014c6f8cc285d7419c0b3907685cb17a4b2742e18cfa19ec67742dfa3de2bca16cd0c700b62e1a169d11705a619fc2d342d3a52e39f2165cb2f0cfa2e12164d629178e19f460e42b39606306a151cb3528d22e0a150cf91257603a214fc123024a2fda14dc3b10b4a50bcbb896d3051b0014145c5d70b6e330a13bd4c1013909967a7809c84c704b41b3425f838604ba12ec6f321da1b9c37b914884b70e7ca6a42298b7248d42ea403d807a08a212cc03d263508ee01e8ea8847300f44064235807a3922116c03d1a3908ae01e8ba2844f00f456b4225904a5132110cb7103662c1210fce33036606fc583421b8ad2159cc1c94e484331af49dc8282841f16ec9a094091dfd07ee0fd967b133907f61078b1283f707ec0578661039e206433181fd1b861e7c66f8c9483fb2edc7b581ab163107ee97b81fb03fa201c664421589be083e02d805d18950806057827683fb198c66341fb8cc2073c33181fd310602bc33081cf0cc60fbc16081fa83fb02bc33081cf0cc60fbc160829d03f7206480841f583662efa0e7c819039e07b61f49424839f60d4ab341cd86ee4f22043c0872019071614490c1043e088483641af807a1c6435683b91989069e2cc942882f312ec49340c38b221ed40bc80c282a700f4748412f807a2e32096c09d00ef52fc09487bb29f6127c40c92f70ad216542c985db09b22c6409781531096513c1f592f52722370c046871d2a3e04b4063878325324c142f58673072a0f041278e5d03a2177c03b83451b56395c72c880705dd054e0978b19025220642ed84d929f6164c2ca856925ee127c3dd94bf02a6513c1f592f51b86023438e951f025a1e0c94c990d260a17ac339842f072a0f0472e80771cb632bc403885082a7176c26c81ad1772308c29e8c0e825f04a40978152826706e4613412f9032176c26c94fb0ad24bdc24f87bb297e513c1f592f51b86023438e951f025a1e0c94c93050ce60e541e08e5d00ee32b2094c1930252165c41297af0bb6175c26984d90ad6) (q (ReplayFast.packedGroup 6 0x5406580c909a613649a081a1034a22c41c1812107c61dac9b3859300125234275950f0d8a4c9a00ac5bb297a017c01591870baa0054014926d1e1e4dd40bc81a2802b064c2ed87a30f3a1e9c2dd918725b200ac0998217027e0ed49e6830f08a20e041679341268a00540b28fc11f923edc2ff91ff243904fe2dd81930bb617543d187a7104a0a9c15a92c10156461c96c802b02fe04cca5e805f05620d9c42383e303464d0410d8325027e4d140ce824302aa3f0c7c58fbf1f6e45547e2419d884a05547e08fc71f7e1194a0e4193a5b200ac2dd8133230e067430a819300ce02540909340833b067421b41938266064c0ce9640832704cc0c9819d80523eea0c9c6190c1e185401592c10f5e196cacf96ed26ea05e60628120805718740159235250904ce02f8a7282430ddcb01410f8b6a49e2061c221037e06a460340b5a20e442c246907680f75c7c0908c1880bf02d402f83b5037202740bc84d9046a0ad415382b125820d8c05583ed02ee05d406d807b03aa15a40618233048a5394ad286750086627a061c2a702f202740dc80b500be0d8c0ba807b03aa15fc2b48567023e0e9c0bb82b109b24b041f68331021e0e7c1da81330bb61fdca5e8193056a0a24067808f22ee082c1ca945d0cee3c3c3e48477122e247c325916d10821be42218c4506b101ee26c859500f663cc9699324816b043c198805f076a06e404e817909b2176c3fb82b5054e0ac41aa82cd02ea047cc82813d019e030c0478be1016a53a492385a90cee08fc184874324a2245c8b69169033a1252087c1b9013a070419894bd021d02d602f8363054e06e404e817909b2033c453819326660b3405a95f5086d075602f81b902f2027426c8193054e4b4c1b183a702ea075406780b5264a58bc21b41d5813a017c0bc84d905620ad41b1817502ee036c15385d51da215c4a6383b5037208d41198245320a539433a83ed00865694c4f41c180be0ed40dc809d02f2136411a8193056a0a9c2cb92f727ca4b4c05581c1096e08cc1229803311507069f284d9019e02d445384372f161a8a061c4d9019e02d445382290bd2183cc85405f837204cc04e817909b2176ca5e8193056a0a9c15882892582209402f85b7266653a464a97971092176c3fb80c3021f0da461440c3873e043c5db95351995017e0bc809d09b24b04a5e82b5054e0ac40968197038205e4158809d09b2176c41294bd025a38cc0dc87f70326017c5ff8da31c562da40618e1c80bf07040bc82b1013a13642ed8825297a04b471992c103721fdc11a819300f6491c8ea8677081a017c5ff8da31c562da4be7858d18fd017e6d48e3f16ea017c45f41c185620274a5e812d1c5906e6099809d02f213642ed87f7046a52f40c982a70562521c7ad92d92716158c2cb967b03725a240968e331c5a07046d091ad1a0d07065b49663122e45a40e08e34826702740bc84d90bb608d4a5e82b5056204cc7ad938b0ac65a240dc812d1c6106e61b18177074e05d406d80f5268a5394c5740c38b66030a099c2b5056238c404e94bd056a04ca0bcc179056a331a0bcc09d03760ac40bc8bff02f206eca5e8afd06a206ec65282a7032607540bc834f056a0a241ce8bad03722f045e1865717690d3e25d8c14841b47ec9fe800f000e05d40b78363023506e62dc834f103253ec98f85db041a06e42b192e3068207bc18b4351a97a0ac41af42078c321f720bccca5297a0ac41448331040e0d440bc835f06d306b45c8435f8b2e0ee47b3812c82f3201c1cf817886a3329419882a7032606ec0ea94bd056a1acc1a8834f0d6a0d660d68b9286a30cc415394bd0ef10d3e2dc8819147a35ec1068e5d290206e41a043379cd61ad46ba420786620a9c0c981bb03aa52f4103425588c64122103c1bb10d10756269807b248e066406788a729b106e63b5842f06ee1fc20cbc1d504aa35c20c9c09d05620cdc25c84d309b2325410b82b1054e0ad40cb8109020602742c98207069e53ec14481932a1e3d9c3fb81b908860d445ef94a717a90d4661497fd18290d3e0998e30866f065c084809d02060ac496a812d06610676210819c86630ac464a41978652065c19880cb02ee027493985db0ad63d92198c197054e027419e84d902ee05bc96a80cf06ba4c9205ac0b5019d065e1948197013a0cc4269860086630ad41588329032e002c003809d02ee05bc10383308487090cc2c433186ba055c19897b6840f06ec1038e3086631e8ca87432f871e2bba194c5930139065e04e8177032e15ac28985110c3210cc2698328832f53a4b58974b09d6065c158812d19290c7e650877319050c6ea71809c821f24a44988919108a0fe4087841106362f940d68b50863716fc2e681ad1621043e6de88bf021d08ee7088e2d0a7a38aa11ac5650ca908ae9f092d2833316543a994e882a70cd4a8a4147828e29cc04e9563293e28640d58b8e828f054c0a381b1293e28620a3c199028e06cc0d4823504764a54115423b828e3a2c0cc823b0b32054a11dd4f3013908d65b882351c861664a794199828e06cc0d48e670fee04045b882351c864c0c1db942f1c7601640cc87c1047506660d981b1143208d40d48b71297a347c2cc8e330d0a237448f88c1033212e426c8493081e385a0ccd2d30469051e0d98147013a20cc7184147836606a40cc809d028e) (ReplayFast.packedGroup 6 0x274416824687e7408c9eb43ebaaba02721f4c4bb19490f96247910487c705847eb4207a6ce081c21943df88d633ea041d175034650840418dc52495020ea97948d01050f5e7ab824e826711d40998ca487ab02d4839848b20e90f4e2078ca4840b19f410243cfb1521ec21e1d6af2d6d0ed617293610f250ece275932687530b048bc82c2828b13340a243a386563bca1cfc01d30f10dd62b18ace80bf16dc988401d904602742cb805f003a19643cf87a5296a1f6438b876908c2174a17cc95f2e2e2d42167ccfd172902e621797350745007600e80b9059e02742cb8823297e0ee41d58f67198600140e582f9296a1d7413b42f9813a176c14dd6370639017e05c82cf013a165c41183ab1ece017c3d987b10eba520413bc42f0639017e04e88230b2e175c2b685db06ea197c32c87170b2e017a05cc2cf013a208cbd484d101723b3202fd4b523a21d541bd9860809f0be452b897e803b027496186d5009e02742cb882300be0e7c00182770536530cbd387990f4a5b94b3983b90752515c0a8801c873f017c027809d07720d9a167d67101390956b8b8b8100b634a200ec11704aa00747e084631f790076539815b1fb23f4c00e8fde84ab0224539811704aa0b3a1b7c449001a003c99f42d59f6a29ca14dc05f04ee013c04e94c30772208c45c91b105360d9a02fc27707ca017c16a809d07720da216ac8230ebe5a4438b87b284234a0c1cf89f280bf59bc04e404f84ee013c02f88230d2a1a2cad386590d760f9202fc823009e1a5434582110d760274027882324d2017cb518984842302742cb804f10461c5c32c8769159e0b5202fd7af0139013e411957900be013ca6187cb0785017e1ea837510460abc04e834f09ba52d48e887290f4a0f3a027c82307be0f54abc8375009e5e9cb4a960107ae0de41bb837b0e524fe426885f507a625b2027caad2af2208c02f91d10b2e0dbc027875d04221aec4b6405f86de208c1ef804f0eba17d41ba82110e5255e41ea837906ee0ecc3e983d312da0ae41da81f709ae017ca6b844887a71d0415c404f86ea208c10887292af252d4bde896d06ba013a1b7c3d32af2165c2b08aad06dd0f4e1ba88232af24744aa0837b0cea15b41e9836f86de03a21e9c375104647441bd83d28423208c1ef83d52af20dd432f87250cb217d455682b904224ee42cb93830ce90f7e3aa82d50ac61f52108c2b901d2084433a856d06dd0f561ea809c87af196432f83751046584cb00875506f642221eac37510461cac32c865f0b2e52d48e8875506f617d41e9c67507a315b42eb43cf8f2e0de41bb864c878703a41e1889c86eb02741ba966e878f300c0d48b6c87771244247909e86eb1c1cabc809d09a21374a6184d71f12095441185972d220f1c3ae842f25760eec386871306ea515c9af4375ae4a0dd212ac255110d0dd61ba843a878f1c1ca5a809c878715841b743bb8eba5bca1dac6590f161b040fb8648875720943af96910e2a5f041f985da874b52f403e43a38eba52d21cfc1b3037e255a1cec43325f610c21cdc5b701390e6600883b70e8a5dc43fd4389a89e02721bac45508ba436a01cc2cd07b200e21afc4d906bd0dce97a803b27210dc638f828686df48cc8bf93bc86d30da45394339906603ae155949301d50b7e8fa844a81d70dbca27833924ce03ac2ed84d314e60b7c96d8fb485bf10cc21886190e2903aea5f82ab07b6101c1bd947d2f660ce4075859509a61c6c97794c705ca0b7cad840eb85560dbc1ed840706f6513c19c8a7301d6640c14281511f6901ee03d971f1bd903ae0e7947d05560f6c12497b30d5a29cc933836f080e0dec8eb944f06720dc47da81512c9a16dca2b8563239a09fca24892528460d047bc80eb283a0cc485243718b264ea4a26436f87b60aac203837b049210248eb8339022e164ca879267310e52fca7d85db09a6640cc8797c106db1e9418e436ba89a045a1b4c1171f750d7e10d80bb01a90d4687b86db21f10d3e2cb809c86730d6c1558101081107160e2906e86630b8c17ac2f518ae32f217ac67d05e90b8e7338c550d02339205fc0af017d0b6610b82d909f5095610b825508a6016c5bb42cf9f16056c7c642b185625ab215ac9f5037e25aa158d7cb00525eda153c2a7209e1b7c82a42a78dae1ba482d4255ae2e114a125c061136d091621797350671090e43685d6846740540b08fd4840b0f1c10282e31ed9076e1da80152a3a076cae0824a845300548d54221a3d6297c3fa421b89b2035a0cec19d015504cec88846508b240c202fc04306861e44a404015813a017c15a82a7056252f409980150d662324b498197037e2e3c046820b8d6a2e4a0eac6b51995070619b8e66802b005440c85db297a017c158871d1309067698f802b83f6505a00ac0150b7600aa0b1cb7f035206fc5fe401582c60a9c15a80ab002a409a0b1c2a7056a02ac00a819d0972058c22f8ca50bb61e9c23b416388be04cca5e805f194a49cc0ae82172036058c7e280db022a045c03981db1f3e3fb424693e8833b0a9c15a80ab026606740dcc1692035067615382b50156410415382b501560054a5e805f0562032426c819d194a09543d393fd0f4a3204a698ed2833b06844c24193888606cc0cb41798cf6387209fc56327a5005600a802ba97a017c1588984802b017c15a817f0b76))) (q (ReplayFast.packedGroup 6 0x12615b80491339123615b8049258603a2245c1b114e50ab6970938d240246f2024c09d0916012458c81bd14e64ba415682b72c6a5b0caa7883507ba54e408d86ca8917012458c81ab176d012613282ad056e012404e8835051a2a540d88bd68093027413282b70092122653981b1176d0a362cc828c809320d4024428b837a06c457d40498b3201241454487b0d65662242c4cb248511f61f08142875f0ebc7e64479a7c2515a237c46f15e1117e0e18bfe8463117c118898288bf06ac22f447596d62bfc0db896a88c716dc231446f92b206dc58940938356024a236c2812e4911a62c996b0846f39447218dbd180e4e246f040ef99d203bc11b8c7088cb4b0404e44638a62158ca7b945687a315941e844618df64eda22fc1c31801117686d8f8f21c511469a790d6852b32744cb829518b5097e12f80e8887f114421f4457898e32921ccc54519490d4e22b8ca485b3431c16c432f801e0e6201cc35300710c161c8832e833b1c3c0ce419989a60662116c305045901de1f78076841f0434107445b8412634200cd26700310896a088224862f00ac18b428f81e60a3a096c3ef0259028e1f780a287bf18e41ef404984ae012222cc34f0eb500b6016809c811b023404e4455802a51ca1dcc3b90139114e03998ee888b001cbfd443b9d92560a1a5c34d069631ba212d50d14d90eee85083bb20c9107e7188e3526622ffa202d32307e50ef6307990e876b003cc83430f9c824b1216bcca5231e488cb6c41df83be0b5a015c09d2aee35ec40c802b0f0a543ca2b92c104864f8402188cb23fa1ea48dd92c3321900ae015809c85ff06cc53942f98eca2bd2160c3e3202d0a1697284eb314507bebaf95be805716f43c28819093e474c015985b03f60a142e9837503de1a92142c785103200acc2d87cd03f60be4ab784e280572064ab78785050a2064abb87cd260e0e041bb82bb070635ec1dc802b05821ea43d8876505fe22d48b182f90a2d0b060fd86350cca1d94b9642bb85760054160402ba60e0e0c1bb83810f9a35ec1dc802b061e1d9445a916306a30cc4804402ba60e0ddc1c087cd1af620643c282ff2c9200ac3d842ff90320bfc3d481fb0c6a4882199c2990526310a17ccd7b10321e14a2b82432cf646549f0426f82f2327211fc54b194907a6275988925ca04c40f4423192d606b44fa4215849e1b54198861a8383136409f95b5259e03fc21b98fc829b1dfc27841478a3e14748584135a15a1484874412b84120ebc1ed8394807b065c0e498b88033006401e812b08e604cc265850c825720cc06d91dd00861ec41b2835b06c20a840a6945b022d00f641987b306ca0d6c1b082a104dd0066228866303f654f401e8231252a11b4176879710665f0499c8289252a12e4001879f026a006466f8f37243650ac1da8215133900663cb879f02b20be41d695392fa61f141ed823f09fe02ac054812b143262e45048147229e41f400c9124828f19ec50d412b815617f430f8443038206ac0a3867b1d3204ac5a442f98f3e036c08d80212e060bbca1580ab084a2672177c41f133904d632580db1f9a0f6409a9321075e1ddc9379703083e28647c889a512b20bbc4d342318cc2198c3cf879703f620cc15082f90f1a0ccca20823106a23902118c3d901b6044c1d687c30612570c11f942b046202ac2bd94d085f30a84419826f05ee0544c468593289611b49d642a184ca637c1708150807b00f41b2835b06c21e94137826531be0be2137c1173212164cc7c403daa7a07ec330866310661eb41de83db2856542c044803d0b761944b3992e90bb610247bc86ad27e64facb59824319860a8410ac331042a3e7201ed53d10660ef41ed950b285602243d681fb0cba198c06d803d252a4f3c235824304de5c0c202899c85df1fe41774405a856107a01ec8332a7a0ef41ed950b05f210ec922953d10660ef4a15866307b6542c17c843b022e0ee435682490f5a16dca0980072e064b6c20293f5007a464c2bb85690af623e221dd44b08d620fa202c65d0cc23b24b59920b0676615c08b850707162dec338939485f3390417c4091976e024463043bd906607ec33180db0bb610242359215057a0ebca42840507ba02a41218cc302ae0ef421d899c877b00841de80051ef9090e2db8242887750bc212c61f0886331c0d58419964a1ad4586426f9066106499c83db244a550c9e7954501121ab49378cc306f20deca2687570ada19d44d8826f06760a8420fc6ad066217f2150c2a120a6269c3b989948833079466f43bd90660be413283518ca2516c1b442f981b605441708f0302250b260d8899c85670b24159425d84ba43b41a890ed0dc21bac87f40458c8e01142db844e85cf37147dd42d985b234c2167c2cf05f103be64b8b1301de31c2078c3bd013a0b9c07842458df60a02078c245013a52f41de841f0b76108c07883b908320da2211c17706833eec5394245813a0914a6940df81be038c20a4245813a0ef4173824481e3005401380f12d3909161a7809d07d613641de84d3048a52f420f85b7194a0ee43d2834108923fdc0e582d5a1760b52210c8250139107e7b0809c882b05bc16a43438aee15cc989852706850c1e183848100aa0332207c15f1fb9102e7df815b1fad100e04e882d081103c600a807301e2229a05dc0bb01ad10061498c6087eb) (q (ReplayFast.packedGroup 6 0x7c4acc84ff086d07c600a83cc838313cc230407780ee027453981c103e2136406584dd0192095a1e2c67f225d095e04e923f285e0dec1cb8377002a46dc3569575245a16641a2817b05763dac12b87a728ae4c8c157c33108c1095e00a86ad013a16641ea828908fe0c7412384f305660b4c97383c5050e1acc9af98db07f2457ca9941f194e6027403b81c10b320f540bd801525a6176c09f85d50a2252fc41287a70f461e7415d86ad07e604cc9678257086210dc02285f70bd2113c017833120a6411c311865311be1b3c0f88ff8838301dc04e8a730a2a14e426c85db1032027426c92d30b2e15fc2ed87f70b6e49cc1a283d502f60a2429d82af087a0d8c29e97a304b6070229ece3301de327229dc09d09b2176c0bd882f057514e604e85152376145403b809d14e652fc24885391cba1e9c10682428a73027424894bf0a7112462db84912a1e13ac0b58f628a7300543568539087a11fa29cc0150d5a10c421780070bd2112c21e8531a08e0eae9a7903281730eac05c43cd88922dbc1e6451580ee29cc0bd836304c63252288d03d30ea14263d383f289ff17a4227932b079913ee123834703b111fe8128697208d1186916818e887b0f5400a84fa848f37e49768dea831f40cc7c7902480ef29cc03b818f063d070621e8e32831f02742db817b297e0aec25395b5234a136406580c902ea108ca17813b01fe0ddc1bd801308c215cc23f91cd031e0a1a03bca73013a52fc1ea8015048e01dc06585db258205d421187f710160c2cb2a804302661e8427f8661038113fe06580150662005435683d502f613fc65983e9207d141e079923e863f0f5421e825182f6325203bca73048e05ec04e94bf05760f5400a8175084640f406d81570df6010c02080cf09b20c7c40c85070a2214241de936527b2094403b977531f514263d7865b08661422288c4230f421434284c43d0b5d141ea5f830b020650bc1bb837b050e512447b89252c1261c218fc09d14e60f540ba903d02f652fc15d842301b61bec06784d902ae0104123948b063e0c2c081942f1dc609e41bb850386f623dc143431f813a108ca5f948b0a1a05d41ea80db02ae010c123817b05760c7c3b281cf087a094600a86ad02f6094218fc015013a108c286817507aa036c0ab8043297e091c356817b2e4204b490882518b5e13cc72e9053063e3262123c09d07aa20941dc85db048e032c1d58175084646dc128450189b6447a27fcdf91b7a2efc64e8cd931da339a27dc4f304e713ec159418f84e6063caa686450d9113ee0d682a287cb05d421183f301b661ca1eac09d297e0e2424040b5816a0f941ea448182f60aea165c5eb084e1202151c2a3166219fc16544f382f6005407ece3301fa347c33e86851ccd13c68168ef5208913b661081a903662daa274d41101ad050e3c6814286af0d5c3b396d0879f15842b183ce89cf166404e44e58092528a270c8e70259136e34b8f8f2261115e22b894889af1acc2a997e0891b16548f6445d8932142a228cf8f2001097e22e806f8d2e1142029c06f091a136c26b94a314e6014c074406f89b6135c074825f00de072405f8a7284bf135c03784d709b6097a02bc68f00ad137e7bf97c51e5e501a267c5b70c55131e08f84c594e613060e48c9485a30b443ac896e869710941a58349884a320c1a48c70897f413434b902c882f412c34b902a86073e547c78f96858b3e0464a42a9a09a4d3c81d4005800a330a14ec05109890a5e25f8e2a852302bcc428294823f047c04e4215903207b20f5c21518a904be81c8f8f2055047e1449339192a0a7405782970522070c1fb83f1017e04bc2378b31161a16eca4383e7082e4bac58881a319862c9408f8303113e13040f582c5161e0aa48c686990d823b2214ecc95017e0a740e18b20897f0f4c70e432183862c6a059c4bf264612fc0598fe3064218e422580072c664004304801f25ce3fd49fe8fcf20121e7c80784c70f4a4032263c4f9063218c43999301120a473c47e88d90e96106a262c49b09010c8625f93fd0f3e5c4c04e40d1813a512c2db8909244502ce25f94030c721e7c3d39005201e3bd480084c705f6182ca788677006618e405980d125ae1312068d44b06ea16dc19097348167483405980d11429131e28d8521089a3f3a25fd003097e3e3c80084cf098d135638a809c897f400c2638f8f2002183c7f190090c061e7c3d387a5201e4044806851d0c5e1ccc971900b0cd212fa267c7a7094658dc38b8f0d2ec6238c11e44c7a00a4f5480144c58166034407444bf8fc24b3225ec4cb013910fe978843e8977176c04e44b78b6e480a259c0a9014e00ec7f344b1806a0c6445644a996de035224ed38b037505ee04e883302f652821e6d78d019d0ade5fd87f917f105ee04e883302f60aae26985da82f705ec04e8833093a0adc15580150952027424f8c8702f60274419849d056e0aac00a83cd0b6e00ac38d84a98156332c35a86ad066245443fc8cc889271fe45e143cd879a00b45db43cd998612741e6817b013a20cc00a82890b66124c6608cc9189a484433e85db199612e435a95808927027493380dc82f7027424e80150fb659cc1dc91bb155a124c6438c77176e05ec6618ccb281e313224ec2ab18c1125694a809c89275d6c04e44918b6e164c2eb97b70f46108a247c15f1fbd) (ReplayFast.packedGroup 6 0x43a02cc0591c5901de02c95091c59016603b84d31cca03141e581b5100201dc2698599261601649819587025203cc7468dbb0b1e096c1a6834714e616746fa40f38daa0f1202cc07709a613640da86d50b324c2c00a960f01e61ab409483c500b24372079c07709b2134c0da86d50b324c2c00a8825169e111c09482d6818b3dac74740779ed63a3c2cc930b036a01dc36a958701f603147328599261606d436a80772b0e03ec06280f281f701dc8c385bb0ad6051407d4129853234d203bc01500ee043603c80d681f70bfc61140779ed601dc7328e8f01e7176c4128e8d0b324c2c0da86d50bb620943568f6b26ba30dcb3285a90fee0054208891722d2308c3f386b304ba1e9c0d9835f14e501de0da8f6b0b324c2c00a960f01e6399436a83e907a601dc86c882505321ab4897911a81e71b5469e8e9d1cda0a64400867f07d243d487788250d5901de88e83f721b101661e98e80802b005403b805907aa09440d98c2281cf0f1c0d981bf1601032691180c9081640849fe80cb9f1e40ba064d3d51dea407c7de93fd02b63f4a00ac09d297e01640ac83d502f6027400a85991191005602c8015036603ca00ac09d0b6e1754065831f285e0e5c0c892df02fa03ec26c80310972005409494e90d5a0434073817b05120324719813d0c960eac23f960f0313643c285800d8bd20b2c006844a827b1c0482388f50f36246414294c91b4104e672e828482530274412810d813a16dc07a84a7013a176c02c83d502f6027426c823f09d90416a2b809c81f702742db87f701ce175c2cb802b02f633a2073c17b1c6203fc015809d0b6e01641ea8015051203ec2cc966529d2636c06592df1d2a041461f82d30792039a082c3cb05c6039a07fd1bb013903ee02c83d502f6030a07ad50f013903be0fa8c9c81c342ec8fd40cf803a38ca03bc09d297e016403b81b304a1032604e867709e601e497f40c580f20b7203bc077018a033c1ea8c29013a2094a9091b6818b01dc1ea8afd0f82032402c83d5002a0a2407780e1056603141e587fd1966163c12d834d175d039e6de96bd1ccd031602c83d5018a0f540348c2a81c302742cc83d509a6531c5e183d5177e00541ea8bc90512016404e82ab0fee00543e080ef2592605403c80e701c24bfa073c05907aa0312070c0150f820b9404e88bb06f60ddc15587f70b32134ca63872d00b20f54144810d01f647bc5f38bf3069a08145eb87ab05e1032603b80c9019f0f5457e40c980b20f5498180c58a7e308203bc05907aa05ec0df8bfe80d3484404e405994e6027403b84d3002a0a2419185db046a1fdc064830b01c203cc0678059018a01a407f82ad06c60ee40ba817701ce03d402180410266192c3d095cd2eea0a1c35981292a6624a4496884f1082041409c86f9164104e600a8b31164619f4590412982f60d64650410582f60054bb581ad0312164471940ff81c21202067c0e102f60aec04e84d3019e2f1404d93a681e70f545db40ef87aa05ec5ff40e1813a134c95740c9813a01dc26985db105e027403b859509a64b4c0bd80c9088a0aec070872d00f203cc37d98f281c3032404e84d30bb6165496980ff083a027406494e90ade15c42ca84d325a611140bd82bb002a176c41283c101c263cc0968e3306460f54082870b01de1e9c209817681df04b40bd809d0bb6209471987f707aa04cc021815701b605dc1a280ee820b1fdc0ba834506ba03be077823681ff11c4acc847700861e9c0ba40e184d209c437d839510d603840b740c9813a165426992d3099a04b4128407782f602745398077020a03fc094813909b2137406482bb261e04b409e81af038205c6973817083830c749b38530835f05ec15d809d09e64bdc0d7918501720c720d7c3e102e20c742198503040d05c6a40935f1fee469a09ec00708920c7401481708273027409480ff02f652fc1ae82bb07c204e4067809701365c6c1f24139813a0054062978d07ca04cc0ba842323c2461c29580452b7104a607f809d07aa05ec00a82890c9604a42ed87f70e460aec1f08139018a127c1ae879b104a4c3c9ab8175084612bc1e086ad025a008408d84f3230e3b742b78335050e1acc20f413982f6027409485db0e460aec07f83e1013a176c1ae879b067e12bc067930f084604e437d80292b3104e600a809d0bb61c8c41286ad06ba0f843cd84af019e4c3c211920d0df604b408381c0825303fc04e817b002a136426e80c91cba0aec1f0849f261e0d74094944902ea4d5c14381f7240a1994306948b296a1fdc1e084f300623b7419a40ff813a05ec00a859d027263848db942f247e141c1bc80ff297e0d7415d86ad25621bec98780cf09b2483c1574139813a167409c84d907e604ccc7095b5019e48fc99580ff30dd04e604e859902fa05ecb0783f3063a032c26e80c925ce50bc15d837906ee0dec1bf828711964d7c00685b706864fb2082ca7300ee0d5404e830b02ea108c8c0813d027207c412b933b013a176c8c980f5020a005409981af0e4618ec1098459087a121c23042578846005404e84d909ba0c347fb831d035e0ee421e846083e30d5404e8175027a46040bd81f109b213741868ff7063a397423e82ba83e30d5404e8423020a46040bd85db03e204cc39182bb07c2482cc508e5c83e30d540ba81390846041409e9181002a))))) (q (q (q (ReplayFast.packedGroup 6 0x842cc953b076205f4080950b2332129c9fd97712cd2116c2b782f300d5084ec6f809c842302ac35682b308863dea107c1691d95082604e80af05d907860d8844283a7389c4008e7e838b3c9c802419dae42112a088d3d51dea407a074ced51e4e3b62053c78106b60f64a2d8833075a1d9c16687c30c520d5c0888f030f660c243c594991de24f640539441285615ec0ce94d0812b0d940748095106605dc0ba80192915028eab180a2835f42dc290913c834b009406b415382a629cc07c82c8833f0e6411f8a150b6e543c253896a82f7283c4b880611375054e024933901f203a40d884e5044d051e0d889688283084453941358552488c0cd410da1d60d4c870410b84125aac13e40f989ba0272072c0150489034e2ff81d2814f57d421d409981ae25341f9409580924d2203fc5231e3901c6038809d2ac629cc03f8083836627ca03fc065130101c604e956314e64ad4032c065013901b60a3813480cb019408680d300ca168c942806522ba043403f832f260656ec2d1807122b6236ca17806d1dfe0c2c0be9229099612941c085bb0bae020c9ba803f063a1e9c3d0896e810716ec2eb857d2b3e010c27a831d0f4e0b4203fc06522ba099408685a300e2456c46d942f00da3dc4b9282b90616604c2dd817d06ce4d7491484cb094a3d742be97e9023213ac66185d700fe4dd4021817b0732109203fc03f05120c72038c065021a45742dd85a306ee587c0d1807100fe4a12038c5bb06ee068c1db83bf034a0dfc032810d22ba168c132817d26ee036c14c935d0996134404c80710d62027c02a81af2e4a480c1728f0d033d01c6032810d076e4ddc1bb85bb0346036c14c961f034a029c9ae84d1099645741bd826505be01c41b3849f0746512418e407180ca168c2dd915d021a0efc1bb81a3076e4ddc06d829926ba132c268961f06f6069405382df012a09940f08071010502561728f0d0639020e032810d06ee0dec0d283b726ee16ec0d180db05324d7426584d12c3e029c77f820f044209fc10982aa80e3131c17881c5131d0196041809d074a16ec2cc80e5051e48fc8ad807100ca4d341934083813a020c53981a701f2042c04a80152c424d1402c80d509b20e6204ac1530106069c0858555076e50bc132968304ae02540a0940731b20b72186c36f0be2111a0a9c083034e042c07c8555076e50bc132809909be095c15c409984ca0ea204ad725253e3dd2041ca7304ca095c04e85bb0b32020c00a81c702a60c348db923f1ba2026404a91e301ae137418f814900b20ccc29f8e8286670e24191c33319290c7e1b3831f07e20d2218fc6ad06624062186c09d2d060c3404e808300e201942cc825706460c7cc08801526ea0354acf80db09b21374b2386ad038250040c74323813a020c00a82570646035426e83308647166418fc0c725090c3604e808300e20994c08836706810c2e2cc838706fe3bfc8ad41c79ed60272041c09d1ed609940418257038d0bfe256809c85e30fc44cb41c7858a2672041c257013a050413281c7301e020c96182c305bb1ab41a840838106071e12b809d14e609940d28f7530260ae41b3825a8107095c04e81410076020a0a0c5990b76071a041c20f013a054c12b935d05ba01fe2cc85bb00fe5fa424d981101b605047ac808285bb054c27182afa49e0272107c09d0b3216ec91f80db0316083c2eb42ad98960f4c627420f813a48fca17837705320dec2dd85991ba2054c12b82ad055e0a241079342855f027412b8153055a0a64ae582890557095c04e82ad05560b7c18e42ad84ca555416142ab84ae099423980532c6a0b0c5398a7904b605241b3420f813a50bc1bb85bb0b32374491f91b704ae099410791e30ae613ac04f82b9033e11cc24296a1024e29cc356803d066243fa0cfc19f04bd0a669048505041d0a263d3825b14e50a1e24c82618052142cb19425b82d23ffa0c5d35d0139054e132809d0316604c1b38a730b32456ca17801502a603546e291431ffd054e04e80150b32062c8ad942f00ca01c477f838707060994c09836711760e2412b817f018e13749ba8153050e0984b41825a84c30e240558015218a421c8698261011b0234663428781560d9c1a4819721a5062e00a809d0b32095c0f08265034a0efc1448367021a0a1c0c58349018e137435681c5188d0a260d28095002a0524784964100e2035c26c84d316de0b5a143c3bf002a0d9c086818b09ba1ab412d833121a1096e35684fb2011062e539801501ae062cc19410d802a134c0864257813a09941d28a73098252f44ce42518e1a138a11ad06b02c241da109c635042508c631a809d04271994a249365010201da103c4d90139081600a80d6836f136c280934f222906460db80fc810f06449f5808683ef43847c790ea83eb0ddca3b41f1a1ba3e3c87241eda1ce3e3c86f41b589ae2b620d7c055009a12d200fc01f0835066e81d8f8f205906468148f8f206d05ee8658f8f2199051631884b0827b066c61040cb81964082094d3132901043e118847481f716dc29280f3094e6002079c7f70ba25b1a062c813274101de79d81ed263d016600a8599261606d436a807700b203cc69a9471018903ce2cc9381002a20b40018403169e14341fa844706d9031606281b500b200b403b80f306720162079cbbb196e31ec66d8c650742) (q (ReplayFast.packedGroup 6 0x1eb20f6c1ed03e21b640fb441d836e1bc4376841ba26a3e3c8914413992a029e00a8300813b029c04e40a3814602720cfc19f01390316062809c8823127404e41b5836a027207dc0fb013903ce079809c80ef01dc04e4403a742027202cc05901390ffe248809c817302e404e428d851a02721fdc46301390fe6654809c87eb11e404e43e98a6e02721f2c46901390f569cb809c87a312dc04e43cd899e02721e5c48d01390f26259809c842b085404e4045808a027200cc01901390a86150809c878f559404e43c5b1aa02721e0c3d101390efe310809c875746fc04e4243848602721bac37501390e761ce809c85630ac404e436b86d6027202fc05f01390d7e1af809c81d703ac04e43a9ace60272115c22b01390e9e8e0809c862f0c5c04e43a5a8b6027217bc2f701390b86170809c87475afc04e43a1acca02720ccc199013904fe09f809c867b0cf404e421b843602720fdc1fb0139069e0d3809c839f073c04e4397aace02721cad60f01390e46a9d809c871b51c404e4387894e02721c0cf3b01390de6ba3809c86df56cc04e436da52202721acd2ff01390d5ea25809c86ab499c04e4351a3da02721a6cf5b01390d2624f809c868f3c8c04e4343907e02721a0ced101390cfe7ba809c86775f2c04e4339a8be027219acfe70139000e001809c866749c404e432fa5d20272195d79f01390c9e969809c864b534c04e431fa986027218ed42f01390c2ea18809c86134d0404e4307a89a0272180d33901390be6a4f809c85e752f404e42f1a6ea0272177d23f01390bb69b2809c85cb4b5404e42dfa50a027216ed2c301390b462a9809c857f16e404e42b9905e0272147c5bb01390a1641a809c8507134c04e428189a2027212cc8190139094e2eb809c847b175404e42178ba60272108c5d10139083e2e7809c83e7165404e41eb83c21d420f2c6972001078611e80f12765075e3368306824f049c06a4195813a16dca25879b0509064631c92e725ae0a0207bc09d09a6005406b80d5026653a41f9803f0b6e12ac99a825c81a752fc04e40c1813a164c9f140b78bc20272035d4fb013901860308962802f0784c5c4001813a15bc2b385d70af20e4c2ba914101e6014c26c8001002e01acad680b7070e4d043dc87bb042220cc3dd80ab0f721ab415f85171e8a3d0c0c898b8816f02741c38579072615d42b785670bae03cc02984d90f7e0e443de87bb274a09f414188f724d5000600b828f013a159c00b915b032a00842bc83930aea15bc2eb914101e6136403e8a7300a600041c887b9016e0aec126932700e24a8c3dd80ab007a103a05bc09d0ace15bca9f406b813a1ee41c3856f0ace175c2bc83930aea4504079805309b2005c8ad8195004200041c8806b0182034c05b807d049a29cc99392a3053d02de2b387b92b5a1ab41988f4d1e163d0c1f880b7132d034e04e856f0ace175c1c985790aea03cc00b84d900e10306161828f057501ae534806b1339005e00b80f7013a15bc1c985790aea159c2eb80f30f7e1ef4c2b879d01a605ac0eb852f0182330a0ebc15908ce3b6c76782591d6d034e1b2809d0ade159c2eb83930af215d407984d90ade0e1c06940f7813a005c2b783930af215d42b385d701e61364029914103ae0274ad487bd0f7e615c2b785670bae20cc2ba87b907264c9c0008387071a05d40bb80f7041e1e54c53875703e6010c220833b02ae07949a095df05764a2c2fd81eb1339083e04e95a90ade159c2eb88330002582c2ba87b907264c9c1c38c77012607949a0961f05764a2c28b864083e7629c323875683af027400b856f072615e42ba85670bae03cc26c8053228200043df87bd070e1ee41c6883330ae05d40bb80db03ae010c8ee87af03e60e9c17c8ec90d4e552c220833b02ae07949a095df05764a2c2fd899d1662070c62341f38f7a00041c883870f72046cb7d876d0042094c2f4844f2b265c0c17741d782ee05d406d82a5314e00a4184811a81a7068c049c46f0126117c4ba4041854606f47c84017813a0ae416d856f0ace175c53981651d6e083c0af83011d763b9c00b87a71db5005e04e8f690c0e15bc1c985790aea03cc26c914100823b0c313865311c2218c06981d7042e005c0448eae808302747b4856f072615e42ba80f300820cac3ce92071dd614bc399846703e63b3a15cc09d0af20e4c2ba856f0ace175c8a08a7301e61364029800107221ee416881651d6e0f0c08b932704a606f415c42d1813a15e41c985750ade159c2eb914114e603cc26c805305a23eec3d18eb70a26476a168c00107220e4c2b785670f7215d41e18117264e094c7c88ede85731ee415186ad1dbd0ade354860b0c261eba155d01d02c23f82152c47306390a7e0b4970c851f027414794bd00fa45e453992b513e60a660d98980851f601404e42898c7e0996225816d802a05b212bc4512005091600a80d48483001c9c24227ac66069600a81a4841301ac1048213044329cc0dcc3991985049609282b7053d01ae04e820914e61664a9d804904ca01ac1528227044216dc2eb80ab08860ffc0dc4221844e0274a18806b054a0824539953b009209940be822107fe0fec253856f048209141928150848b54ec13284430156103a113c209091501ae04e82e100d508860558443037101ae0578049057a0f6c04e945f2862) (ReplayFast.packedGroup 6 0x402c82d828301f2081c37886f5209207ac0b290a283cb0054a1b41db856606a415141d585e65564356412dae2e2862008c2b90021039e0f2900681cb0a4c4c8401188424ecc0728423287600441f980cb0f36111c9fe822a8023004427140e580221e9c271813307e608a4b9a40118842096433b87f7006204b410896cf03b6039c07280110f4e011c15281c114e650ec720808d01c6075466340e382ca3f12008c421287204b433b80150066083c0eb80f301ce004407284f50fee00c410881db0846141407140e5825a19dc00a80330fee00c4210821103b60394b9a80e3aec60a92008c20f0022038cac280f281cf1fdc0188421025a08440ed82592d9e083c33b801500661ab4179943903ae03cc06f824109ea105407385050c160a92073c415321e040412c82a50f4e05d4539840f073218141c480e684831fdc0188421025a08440ed8677002a00cc07285352e6a1e6c15241db8cee005401986ad05e64ecc223844b03ae0394003804326260b540ba816f06c6076a096c421002a4eccc528261048204b2130c1a526cd090621097628217059c1dd40e981d209048fd40e982225aec1ab87f7006213ac1cd832901d215f40068433321e001c0854111a44610bc21885e90a9e04ca065c111019508a617296bb080906ce15981b301f901c600a807081230054049407d802a024411482c300fa091e58c8c95038626720d5d633005205da0c3c01507460b0a048c229092a0d9408086370486091c1a381210c7618d42f7801509c6061c048942b07b64f3c15b40918202005424a84e307960a3415e80a9075e02446614187879607cc0bb8175002a0a341e08cc3096a37140c39461075e02460488bc30ee62ec2048c091161a06ac4c84091933a02440d58fb103aa2c82123c229044704041b28222846f07cc1a880928447522c105d37302ed07461908a12830f00540c341218c6e04840974187857a1f141ed919e824318dc81c823704de0844107824709321fdc01886371dd20984a0086371f4218ec7fd863520b2084410782470946414c2418fc905de061c0b281211fe20cccb3a87a7230228c2090c1d10c064a94111886110ca2cc436788e902424cbc98c961b0415091e1de824684df08dc114801509c608dc11486350c6e128c829905920be1b64663424784a61e9c2114237846e18dc9ea9038846f18dc82142298e461c9425d40a380fa02fc4cb80a3131d07d60f9839b03cf040412941e3858e1b8c36e913083b30ae425d41d38bea1af43f1410f9842054c08741cd82021ec20b6ccd703e244fa096c16d1e4e04b20b6c16d27aa3bd4889416d82da44620bcc1d3100e1fe4714416d9f1e44b2096d34f0d2e4442085c32907ca03a4004984681cb0e6c072410989d60f52072c329076502c63d384ba812f086c02680d480ab00541614027800e10c41cd813b02de011c007802725ce03e4b9082f3070e025c0728055293a21ba02ac05508fd025e1cd8027001e04ec0b7804702da1ddc0009721070e0bcc273817d000e10c40ba834d0a3202c439f93c1012d02c61fe806b07d9025e23f802701f2015607f83308047011c01380f90046112c179841f016207841ca833108fd009e00a81d88047008c023839b002a03e422585ef03c2042409881370a4e05e4096832901ea009c02a80cd2bfe0a740c180f280ab21cc056805501e5009e00a9837012e21cc0fc80f28047011c00a88b107e603e4973844b0bd207840f381e30046009c06681cd0efa042a0bcc1370262011c021801502f203e40fa92e7089617a40f081e703c6008c06681cd0217042c4534179802a05e20fac39b01f2112c2f481e1085e11fc09681f508fe0de40fbc2f505f107d607f80a6825b0054c6941098212011c00a816f00d207d491680f908fe112c32183f503b6008412784210661042609d816f00d25c82053c27301f901d6034804702de05d40fa8363088e17bc2f88449069a001c00780150406621c08d877702fa139c1798001061a4ec415f80a700e901a6023816f02ea07d40fb847f01f20054081810907fe1124101812d2f1a03c4180806883ef48b41ff96ba83eb011c00a80d501ae0fcc01f804d23c213a20edc1cb02360e6c06f853283b30b940bcc4e907e5055e81e81570862037c1f2416b8a621bb4083c6dd209102e61cd9212808f011c05c82a4808f076415288b1026603e40238423245a50ec8c085310662005412781f508a608a4096806984de38ca023c1d9054a22c409980f9002a091c1128329008e1fdc10780a700d200cc0e0853130ea041c2168025264e22d49d992190d4e0334a1f81db09d619bc1bb812d04fe229c2088e3080d300541128329158e22c407c8677049e031c9ac802500ce1864165806902de1414285830506fa46e2034c0150cee07d4184824f00ce0d140b599051e5249dc09680691c6605e411b4047848e011c00a82a5044a0cac07a81c10016001cc3a835d02ad011e00a82a5048e089418382bf0ad622c409980f90cee093c0fa80c726b20094033861911ee0f940fb8f4b02d6011c19687a8848f0054180813301f21ab429881d901fa0b8c0dd827283b304cc07c82a505e6019436983952aea02c4081859d29f24d6417d805902ee1864298834509aa0acc0ec824700d21fdc9c482d2883f17148db41f7a3c20f920f8c60d0102))) (q (ReplayFast.packedGroup 6 0x1be1038283005a09da035c207050600b421780f9002a0784035802504bd01ae07c828303c20094016806900ce081c141842f05f201ac3728075226501ae1038283005a10bc008841b00cf081c141802d085e0be407c801500ce00440f08069018e009408686e3010101a614180f9116a03c49844067840e019c23f82f90dda081c00a805100dd019e17c801500ce1b5c376900a80cf081c23f402d85f2008414180f9040e005403388f700d601a401680a7000601dc063808a80ef01dc8a580c12291000e30b86130006510c35640a7802a0be407c806711ee01a4016807700d60a0c10380a7018e030487c91492c6e44841fb8296818f1bd436f900a81831b9487d90f70fc258dc86d8e6b07a63a1a053c01505f203e403388f700d200b403b85e9040e022c8a59637004a106a045c01505f203e403388f700d200b403b85e9040e022c37191012c6e0094086408b802a0be407c806711ee01a401680770bd2081c8a89637004a02068958353227501de03b80810dae1bb4881408180ee453436e90fc80ef1b6437886e921f100b6141801500425a0430580690c1a100c0fb85e901f2081c305860f00d2019c47b82f90042005403b802d03ca0c041c6830b004a29cc08b81ed02b208a203bc60b00d218342018207002a0084b4086110c1e019c17c828319d2430c894907f22020874156406981f2019c47b85e905f200841418207002a0044012806901165a04210818f05f20a0c17a406b81f2019c47b85e905f20a0c1038015010201ac008802500ee022e0db825f0dba1bb40f180759f1e4482035c20701f2020403388f705f20a0c00a8075053601aa03bd63700d101d62f4802480cf17ac2f480f9057e019c12c80770fe60ddc03a834f023901d607c806704b201dcab58021002a0afc3f9838306ee59f403a820701020be414186ad00d501d62f585e90506081c00a92d72902112c9f780fa80d701a420e81ec80d3488c0b582d680cf014403380f9263e085404082a480cf03e498f8389057e00841418207002a488c91684310012001c91580631196019c0798077008e0c4420a4067840e0a0c218800b0bda00ac27a405983360fdc12b40518042081c1444043a0064d3c803402789de036a012c021040e0992011c39b065213ac06d402181f2081c00a802500420afc1cd820f00464c8c12b819b07ee009c0218e310de21b940c791ef0305010e1038021041e00941cd80232646066c00a825701f203ac17c834100671b940c14027840e0084012839b00464c8c107819b002a095c31a81830dca0be2011c021041e0e6c012828301f2081c00a80e7054a12fc22381e1004611fa010c02104220ca42738025040e009c0198051033500ce01080270652159c2b28563004a081c00a803300860be402c82570de2063a02cd1fb27fa003c20a838d0319010e01080270652139c103804300a347ec9fe820d05a9010e019802501f2081c00a8257031e0fdc3788e308067009c1a7828301f2081cbb1402784220ca4273834f004a0a0c07c8207054a12fc01381e10d5a111c2258073001e010c20a81152e420d8c2294027840e009423f801501ce008e37882f88043008414e85ef0bd6009407c820700461994152402387820a742f78283281600540eb8051004a081c0fc8447008608bc3cd847f01ce009c08c8a7300d2008a013c207004a0054073817514e603040ae4021840e009c12987a700424ff40ba829f14e50086019808b004e094c3d3842300420404210806b01be009407c8207002a095c0c781c10d661b74053819700ce29cc03a81bf07322e3cbee805880cf03e435980a7032e0a0c36e8423004205d40d480c7050603e41038b8f035a110c076813700ce181427080dd1cbd029e14180f9002a0e2403a8a7302ea3c540ee94e5014d0706103802505da060a0d4c2f305c5060e81a8f8f204d058e71881bf171d01d614180f903660bcc0b180c30cf6087a013c02714e6022c0198025040e005423f80e7054a01d47fb935f0233103c060c6dd05f101d61038025054a0a0c06f847f01f229cc2758527082a008408a811905e60a7c9468330804f022c01980250506081c152807509d6149c0ba802386c6009c0114075804a0a9414182071fee17cc03a408b8506081c00882528067081c00a80db006619dc10380db02fa0094063828301f20054129810101160a94060978d0351030600a838f040e04041be817d02fe1154039824d008626140ba82fd1ec603040e5408b84a6081c06d810107260e3c0c0837d02fa0e141c58183004a031c14180f9002a1e9c3d084230a1e00840c68115041a022cbaf891104ae4d6c971827d1e0e31a42008c948353039c15292e7119660dc783832318d1036e0798252804b081c9ac82832822500400a81d5004a070406d85e90bd60a740d486ed05f1036e1038283280200540ea941126b217ac14e804714e63b6476d839902ca057c7e08fd90a16036c147839b041e05440a7805911921f0c1da41d5a6b217ac14e85e905f622c4a08844b2d760e6c07a84eb01e605f41be838f049a5e320d4d00706523b1c762934f2006112cb5d804307364c4c97241a78d6605ac36b9006808f0a0c103804682b3056437286dd0352232414180f9034e07541b3834b221906a607c80eb005a0ce4168844303521062114c2f9002a) (q (ReplayFast.packedGroup 6 0x442204ac01109761e9c0398a7300420d543318095203203f40df82a2812b01cc9ce408f80220faa045c389015501ce0108011002a02c41af406d8042198c0fd80ab00da0bcc31a80210cc23b2400880150976081406a87a700e609ec37d835f2bd20da2036c021067a0d5400a80470f4e0d7c53982f31191002e00884e700f20c9c045400985ba023c66181d9015e0a04060938500120044911836f000e0294392871711625004127800b077a183c0479323012a06140b9879f00d90256392870d002202ec04a80c51df65c92062c7812e4a0f8410c40c1811e076405793230e4a095c008811f133902ee3928300815f023c15c80af01731ec43d9948104160a92057c08f03b200440028365048d018600881fd1412018411640a7a08614847eb40958c7611b2047c39b05720c1c053839b05720e1c1e382dd0042023cbfb922d012a05bc09b9258811f0ae416e8105015e023c0ba40af815e0a9415c82dd02760302057c39b05720e1c16e80af0f3e083412140af83b20b74392830107360ae41c398eb015d029e08f82b9020a0e6c18380a702760b7405c80bb0183112c29685f10bd20f3c1b1839e8177029c1cd82dd05720c1c09b8387078e008416b8049012502e615c84bb07360c1c1c383c705ba083439282d6815f008404940a782ea0ae416e808f86c60e6c1c3830707f60fd40b787890339022ec37932a810f12e40ec807681030d3c19340779966331c261899c80eb115c56c40358c46193c9328034807b00f4539401f803e06f40e48b6880d306840d183e72c69012e1cd813880470a1425d83c1077e014c0a98399047e30840118cc2805f048c092401f932e06fc4ac401b803640cc0c785310c1e007c3d387a50f3e41548289053005e1ccc317851d280a58cc7f580290c0e3f0c27e82e90e9e23ec97189030eea413a017d0530686012a00fd01902d229cc00d818f0a6200bc1408edf00223b740bb81ab003e040c14782230125019e2fe82750c3500be1de8422803f0a1c1de401b8036103423f801b003e3bd481f401f80ea4c8c9fe801100ce1e9c00f829f1291007e03a86390e421e6c829801b0022138c99193fd00d21fdc0188edd07a2120c07f87a125ae08448fd802f07364b9c03b83df003e3f6a03bc2f11f5e103404384f9027a3f6a00fcff9063218c47f5860900ee414498084f9120a473c00f40779dba1e94924901905b6058444b407580ea02bc991863925ae47ec2fe810509ce07cc7be4075a6460e6c31c92d727fa006c17880f50976004412984e703e6282427183d3021d01a61cd814d08f63d7c1174063ad760e6c031839d0012001c22581f90bd210bc90982b080cf05d43cf87a707e9006e00d9025208e183c31c80670a9e10ca033c60f1dbe3b7499191fb000e10d41e884990329006e76e90251dbe3c9c81f801b20a24dcc7e1807503e6126403492e720a63fe4033851b073615f429380d91fb501d630c97f70866002400396bb03f202e200dcf27207e3b7c76e801b20a601be29480690c865204031844b000e0e72034c1f3093204a200dcf27207e3b7c76e8733003607cc24c92e71ff2019c28d839b0afa149c0168fda80cf330c7fb85211fb5006e76f8edd11623fac9ef84f700363f0cb5d839b00c70624916400d80c6003481c934f2095003603181b90736019c77584171dd200340f98068801b0e6c0318eeb082e3ba4037832909d662242be800d2d1501be0318417245a05947e44069893215f4293848e80cf410c793904a80c7019c031823f07323bac81c8ee9025e4f54821849919860f44660406380c6019e9fe848e80c70e6409792230686330a028c4eb2edd0086008801500420352013d03b27aa4112010c027002206941028033004204cc9c28227027e12ec00a87a70f4202ec48a8a731b8a08cc9ea82c080670ca40f99410804f004425d80510f4e004425d806314e600cc013820505ce0b02031c0510022005401387a7017500ce028803300223bd406593f11f55014600883f2808f004425d4033811e009a016c7330289009e0088244804b42ec20540218022005411e839b0951004617c80210506081c00a80cd004e011c01282570066004403a4025805a00841418207002a009410188730bde619c0114047804e0be41038015008e17a43078615004a0142023c027002a00b417c8283040e643c2198009000e011c0fc958507825dfc3d0805182d6010a023c021002a081c1418433000e018cc87802d05f2008c2118415008e06ec1ae8156808f0a0c103990f005a008400a8433000e018c211800b00465aec02384150652053c14787a704a5011e1418415004e00b419482f9040e00540238a73029e0a3c129801101c6069c298402780420054066802d050603e4103805130d208c40238a7300ce22c4013990f00d210cc127800700c6008c03780ab071239047da406f8f760afc90980c5066214c2013c28330d200b419480f9040e10b447b931f0df60afc0c0802680cf03e4028820704620a92016c0f9040e019c118802c80d7095c9fe8fb8805b00b407c8283040e07ac03340338066066a016c06700d6081c141802d085e0be40378075831e1b740c1406f840e0a0c016842f002a095a035c021002a4fac0664067840e0a0c016842f002a039c037806b00ce081c141802d085e0be4028810708fd) (ReplayFast.packedGroup 6 0xa648996332fd606e200dc01b27fa066cb19802920ba3f2c27e8cc0804300741e380c4802b1e9c02c4011933a002e01f8a730042002c008801509ce0c9c04c806d02650086069800b002a0bcc03c955f06b24a9c0cc40158092036a005c02106aa00fc539802105ba005400880d501ae0134037800b015a011c0c9840e8017002c02480150022035404d80d7009a01bc010803f05ba12ec09f8a73006a02343d3879d026656dc009802d007602e2016c02d0115002e024803f0022005400580d314e612ec3d3825b01a2103c04b83f107c61b9c64e4097807e29cc046c0d12e19002e0698049002201bc01f8a7300160e6c1d088c8801700fc5398049002a004406a809b01ae01bc010815102660fccadb8fb5265617a42f7800b0186097407b80970119002e00a801101aa035c02691e30015036e037803f119102e612e80ee8133004400a8126811b004400a809881170f84abf403b802a004406a80d71b8a12ec01d82e508462534284403b802204fc25d801501aa035c01d8dc5004256644a680b9084501be0108355192a01bc00884650042022c06d803f14e60b740468389002a0a4c80581bf0105036e01f8a7300420b741aa816281170044010846505ba022a068c011002a035417380d680df00440c5405180a20fa201ac1690069011e12c8046808b18cc21f4035807e29ca016d33b008a14ca013cfe102c2056c84e401b8036009c278802d209a3c9c822402d81a24c8a00dc0db00360aa477684bf006201ba00dc0db097e3f8482f852119860e6c29a92e52c6e006c01688d7000e4b9c465904d1ffa0a9c2fc8034805b417c973905d005a3ff206dc0db087200747f0851f01be330a06dc01d01b6037c07040e380d629ca06fccd70a69036e06d800723f9036e06d9633003a037c1fc80e1998639740d740dfa70a58cc24c803126463bb41e840db803a0084271819b01b307cc0829322819f05f4252831d05de0edc22e84a0819b330c1cc802131ad032e0308a72815307cc0824095851e024a047c1f303cd01ee0e2900680070254001801d1cd2399c4038e1c800739a4001801d1cce1fe47354067875a0d841ec82cd0f1a26a40a181ef1e35000e0358a7300f60044504828b00560d24168806b14e601ec0088a09003a1fdc19a832f06e65c1ca9796af2d8647dc0e7946100060104033407b803a01ec0e3808e80f71fdc17f801d00220a345398e6714120e1c104839107620a841708213080e01ec1ed8341016e0cdc0549080817b015c3fc82d8812f1a9c18d86aa80e705a47e8402d8a4200b2031c1c3192900fe03580150022008410d806301aa12ec04b807307e604ccadb803f002602f4005836306ba1e742098263026208aa05ec021002a0044039809701aa04cc01f813f0976018c8f080b98f460f12043c0a3012501f60f9823c80d70d94080806b00fa021c05c406b86ca01aa03ec0bd001204041b2830103e205dc0ba801900fa1992063c26723f102f605e846b092902f631c8087089a1b0a05bd18b03be1fe4344408786ca021a052c467016d021e0fa817502ee018c00484950032138a041c419171d01ae0bb801902e9018e00a835f00410186030814715f901860de8f0080bb0ae402c405b85ba0074202805a804b0b74010801d00120d5c1e38a730222021c02d80c1003a00248fd93fd0049016e16e801d0195016600e84ba80a70ee408b404980221252019c3d922cd008e00e801109c5007600e82af00450076008828100b200cc00e8a1b1cd201745c840338022014c140802302fe00cc392800914e6016402480cd01120c7c0e48a1a80930124067405980b20044019804900a600245398399198608fc3938b69037a03d415a405980a60a04011817f00661c9439380590ffa00440048a730c4a2c940de89a680b300c404184be80af05ec02b971700b62e1202bc17b2e2e34ba019c00914e6014c0dc806b00ae016415c8023051e0c1c082817f0502014c36a82a5008604d40198225019a0fdc03040598572008c008800102fe0a04029805900c61cac05284c713390166011828f00a6508cbc088ca80030dfc000405780460a3c035828100a61c8412983c10652488c02c80bd048618dc38b828100a600441288023051e197c0638056817b008c02993fd27d60bc202bd6db04ae015cb92405980a60a04011828f0e42094c194922300d60044991825700b2131c4f9406b80460a04029801100d628241ee828504923c64044828f001229cc129832906d6476c7c5823f0496067a035c02307ba0a14203837b04920a040088f1901120cbc19a8409001229cc02980d904a24ff497e95532d8658d4089938500d602f418140d980460a1414080111e32014c0048089051e05fc53982530652033411f8254819b3e6c757934f0d2e3e5c0318f94819360bc24b8088818f0e6c1408053002209440c8865f0cb25b6c0e9408380c60aa2011c00914e6008c063800914e64acc04140c7801229cc0d880838022002453980c702a6020a063c011130103160608a730732330c1cd8357042e488c06484e701c2032a060c3f301d204ca05dc29107ae0b12057c1f304a50296073940304ad02563fb84ba811f05e4733406d80e629cc036890d00420d543318011011e12ec3cd87a7012a139c1d0818b064e06cc661905302d2057c28e90b30a56)))) (q (q (ReplayFast.packedGroup 5 0x41a200ac00b000602f40964013800a04041c3806b074a0bdc1b4400f81c63eec002806b1c8204041c3830f013a4912002c00b000a1254080805d001e038c035828f057e15c42b785610026005400b80cb07b6518418583b12a16545c00384bd2b5a5dc422d966906e100561cd800501c60a3c009806b02a20174007840e8027002c002806b051e0b84065400f8016001414780e300c200141a083db057e24942b8856f06720ec408082e12a2e101ca13826a800b002c1cd800f000a0252007c00f00160a3c009929313e5004e005828f03920a62007c00b051e635a006c1231fc1002616e802500b6001c91197f70f65001e006800702660074009802303e6006c08080090682094a004c00b0036001c0068023001e0074009800905a2005400b81b48037007400980090442002c00e80130012001c006802b015600f400ad049269e40d2009c00b003a138c009810100d607cc08282208027002c0098015067e021a00ac00b0046004c003800d054a000419f80150281004e005801d09c6001c00682a5094a128c00e80210036061c009402180160a940158cc3039e0e5c06e842704ea267c05d80428027002c003800d054a129424c84a303e600747698031003601548ae8093051e094c3ce80128037002c152804301762672009c00b03e609b4138827504d2015432493f922ba024c050809f232e004c214842b0bea5b6c661823b01ba074200ac015019e0e6c0664015851e033a007c10107950026003800d00d60aec00a8042800f002c0148009003a006c0068021005a00ec01a836707720c5c7fb84491da6003c00384bf041e621ca168071028100ee15d80e7002b0a4400a403596de05c2016c01b0059008600d8021005b06e407140218016006c0048029004200748c28ff7088e138c22494810bd21294003843529ce0d9c9c3831c8043002c5b780208053002c00d8b6f00d60014010cff705e2024a00ac00b1432039414a400980360034010800b000a01ac004801503e60b7c4ce811f012201ea010c00b003600846618ff72902017403a80a6804306e400dc01b0f3a0084014836300161fdc01882b902020e6c27181e9005a024c005839b0efa04dc0348f3d023500b600580a28053002c00d8101098a2672010c39b00fa0034060401b8736003400d8021015e005200dc00d001202a400ac00b09c60302006c00b0f4e0034035828d001212ec11b84e2801b0054006804b04410036005879f0f4e005411883810162138c0f980110f4a006c0068ed3064a0ee4a0c8187058a02ca006c00b0f3e005405884e30f4e08c41c087a5003629cc006835b079600a406c85c70305) (q (ReplayFast.packedGroup 4 0xeac16e80e3003201dc006846b05810036002800b0012006419a80130a3604041d5801b01c601ac1c390bb03f6197400681ff2ca208cc01b80512e060014005810101c60aac19a800907560b741c38017016e50ac00a8f9302c23e3200bcfa51f523e8c18a804480270404004801b0032038c15582dd03f60cd40068cc3005e01ca004c013000a04041c3836d0011004e005801309c61252009c005011d00360358a73000a0404006878d039a07c43d6851b06260e1c03583ef00ba004c03386650c7618d431c80330686048408b82791fca57c43e087e10bca132411c4013800a002c00681010f1a0734009814b00ba07c43d6814907b20d241c383ab00321974764801d074e085c04083750ad20f3403b801712261db4abd8fe50f1e2494001807f0192042c05a401d820200343c681cd08d6090a00bc3ad0f86031c796401380ba14d402f846b02d90036002810101c600341d581b8801f2f042498bbe801b040400780590019003e002800b0026003c0718101070e01ac0448f7d285600e41e18fb4801b0404b7380050026003c071834902020e1c00b801b0d5a00340ed8234801b002c006804e80370014080838700d65b94029400d998600540064017800a004c00780e3069204041c3802706f2330c356801505d60acc091906102ce) (ReplayFast.packedGroup 3 0x1048334019800a01ac080838700120d84007801880370014035800906c204041c3801982aa29ca00bc00500d604041c3800906c2003c5398155000a01ac004800705ba00ac080838706c2003c08b8a73001602ac7e298b9037a020a007c0050012001c08083a7001e4b941fc879908ce0cea007c00509d604041d3832900120d84003838700d6006478281090f320292004c00502020c1c004400d8082429a004c005001600340e681010f6600241d582dd01c60e1c03580170032006c85d850d066a0a941558643089e00ac164800e802f3eec0714013800a002c080838700d6032a006c0e31f76001400580090202))) (q (ReplayFast.packedGroup 2 0xe1c0048345000e0d6c1b082dd075629cc0068495002605fc197833507ba0e941d4961f00020daca97948d266e0f24042801b02560074167805700225c5c12a820100061d32006c005001601ac080838700120d8400781170056001c1d58a7305ba005c00c837928c21ab4044801d002a003200ec00b0d5a) (q (ReplayFast.packedGroup 1 0x2c0008005000e000c0494005800a0044000800300c62c62002c065000a29ca003c489002100160058001003d000e03580be80030014005806b0202) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36638 : (runProg 6 (evenMask 217) (s36638,get4 s36638 0) p36638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h44 h68 h80 h84 h103 h108 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s36638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,(R (R Z6819 u4 4) u68 68),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),(R (R Z4860 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1653 u80 80),Z5261,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),Z5692,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3536,Z7064,Z293⟩,⟨Z1197,Z4954,Z1197,Z1197⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5351 u20 20) u84 84),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2754,(R (R Z5817 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨Z497,Z3849,Z7681,Z497⟩,⟨Z1349,Z5067,Z1349,Z1349⟩,⟨Z2161,Z5439,Z2161,Z2161⟩,⟨Z2866,Z6086,Z2866,Z2866⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4776 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z5560 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3029 124),Z6692,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3300,(R (R Z6840 u4 4) u68 68),(R u65 Z66 65)⟩,⟨Z1111,Z4887,Z1111,Z1111⟩,⟨Z1752,(R (R Z5285 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z5719,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3613,Z7267,Z343⟩,⟨(R Z1223 u20 20),(R (R Z4983 u39 39) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1961,(R (R Z5372 u20 20) u84 84),Z1961,Z1961⟩,⟨Z2777,Z5849,Z2777,Z2777⟩⟩,⟨⟨Z518,Z3878,Z7755,Z518⟩,⟨Z1385,(R (R Z5084 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u44 Z2199 44),Z5462,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2883,Z6230,Z2883,Z2883⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4793 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5599,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3089 124),(R (R Z6729 u4 4) u68 68),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,(R (R Z6859 u4 4) u68 68),(R u65 Z128 65)⟩,⟨Z1135,Z4914,Z1135,Z1135⟩,⟨Z1799,Z5312,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z5738,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,Z3675,Z7517,Z369⟩,⟨(R Z1252 u84 84),(R (R Z5013 u39 39) u103 103),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2045,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z2045,Z2045⟩,⟨Z2820,(R (R Z5978 u4 4) u68 68),Z2820,Z2820⟩⟩,⟨⟨Z551,Z4739,Z7804,Z551⟩,⟨Z1411,(R (R Z5107 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2247 44),Z5495,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2942,Z6472,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z790 16),Z4814,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1552,(R (R Z5206 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u109 Z2424 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,(R (R Z6758 u4 4) u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z267,Z3488,Z6901,Z267⟩,⟨Z1167,Z4933,Z1167,Z1167⟩,⟨Z1830,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1830,Z1830⟩,⟨(R u124 Z2668 124),(R (R Z5767 u39 39) u103 103),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,Z7651,(R u65 Z446 65)⟩,⟨Z1315,Z5041,Z1315,Z1315⟩,⟨(R Z2078 u103 103),(R (R Z5410 u20 20) u84 84),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2846,(R (R Z6014 u4 4) u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u44 Z575 44),Z4756,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1452 124),Z5136,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z5531,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2985 124),Z6592,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z4838,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z5234,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z5659,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3216,(R (R Z6778 u4 4) u68 68),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,(R (R Z6824 u4 4) u68 68),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z4868 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1657 u80 80),Z5266,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),Z5700,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3547,Z7110,Z297⟩,⟨Z1201,Z4959,Z1201,Z1201⟩,⟨Z1934,(R (R Z5358 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2760,(R (R Z5823 u39 39) u103 103),Z2760,Z2760⟩⟩,⟨⟨Z501,Z3854,Z7700,Z501⟩,⟨Z1355,Z5072,Z1355,Z1355⟩,⟨Z2179,(R (R Z5446 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2870,Z6140,Z2870,Z2870⟩⟩,⟨⟨Z696,Z4780,Z696,Z696⟩,⟨(R u93 Z1493 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R (R Z5565 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3033 124),(R (R Z6713 u4 4) u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3304,(R (R Z6845 u4 4) u68 68),(R u65 Z70 65)⟩,⟨Z1118,Z4899,Z1118,Z1118⟩,⟨Z1756,(R (R Z5290 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z5724,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3619,Z7289,(R Z350 u103 103)⟩,⟨Z1231,Z4992,Z1231,Z1231⟩,⟨Z1967,(R (R Z5376 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2782,Z5864,Z2782,Z2782⟩⟩,⟨⟨Z531,Z3882,Z7762,Z531⟩,⟨Z1393,Z5090,Z1393,Z1393⟩,⟨Z2232,Z5474,Z2232,Z2232⟩,⟨Z2887,Z6388,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z778 16),Z4799,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1509 29),Z5192,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5607,Z2382,Z2382⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6737 u4 4) u68 68),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z194,Z3385,(R (R Z6870 u4 4) u68 68),Z194⟩,⟨Z1140,Z4919,Z1140,Z1140⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5317 u20 20) u84 84),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2626,Z5743,Z2626,Z2626⟩⟩,⟨⟨Z389,Z3726,Z7629,Z389⟩,⟨(R u29 Z1260 29),Z5020,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2050,(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),Z2050,Z2050⟩,⟨(R Z2834 u103 103),(R (R Z5986 u4 4) u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z557,(R (R Z4743 u39 39) u103 103),Z7833,Z557⟩,⟨Z1416,Z5113,Z1416,Z1416⟩,⟨(R u44 Z2255 44),Z5504,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z2965,Z6489,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z794 16),Z4819,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1556 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5637,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3182,(R (R Z6762 u4 4) u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z277,Z3495,Z6921,Z277⟩,⟨Z1177,(R (R Z4939 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1847,(R (R Z5336 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z3813,Z7658,Z471⟩,⟨Z1327,Z5047,Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R (R Z5417 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2851,(R (R Z6022 u4 4) u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4760 u39 39) u103 103),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1468 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5536,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R Z934 u81 81),Z4845,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),Z5243,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5666,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R (R Z6798 u4 4) u68 68),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3292,(R (R Z6828 u4 4) u68 68),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z4875,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1729,Z5273,Z1729,Z1729⟩,⟨(R u113 Z2552 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3572,Z7151,Z308⟩,⟨Z1209,Z4966,Z1209,Z1209⟩,⟨Z1943,(R (R Z5363 u20 20) u84 84),Z1943,Z1943⟩,⟨Z2768,(R (R Z5828 u39 39) u103 103),Z2768,Z2768⟩⟩,⟨⟨Z505,Z3861,Z7733,Z505⟩,⟨Z1359,(R (R Z5076 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z5453,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2874,Z6172,Z2874,Z2874⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4785 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z5573,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3045,(R (R Z6719 u4 4) u68 68),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3308 124),(R (R Z6850 u4 4) u68 68),(R u1 Z100 1)⟩,⟨Z1122,(R (R Z4905 u20 20) u84 84),Z1122,Z1122⟩,⟨(R Z1760 u97 97),Z5297,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2590 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3639,Z7341,(R u16 Z355 16)⟩,⟨Z1241,(R (R Z5004 u39 39) u103 103),Z1241,Z1241⟩,⟨Z1973,(R (R Z5381 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2786,(R (R Z5958 u4 4) u68 68),Z2786,Z2786⟩⟩,⟨⟨Z542,Z3886,Z7782,Z542⟩,⟨Z1400,(R (R Z5094 u39 39) u103 103),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z5480,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2892,Z6428,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z782 16),Z4803,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1529 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5618,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z6744 u4 4) u68 68),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3455,(R (R Z6875 u4 4) u68 68),(R u65 Z227 65)⟩,⟨Z1145,Z4923,Z1145,Z1145⟩,⟨Z1818,(R (R Z5321 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2651 u20 20),Z5749,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z402 u68 68),Z3735,Z7638,(R Z402 u68 68)⟩,⟨(R u93 Z1287 93),Z5027,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R (R Z5399 u20 20) u84 84),Z2070,Z2070⟩,⟨(R Z2838 u103 103),(R (R Z5994 u4 4) u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z561,Z4747,Z7845,Z561⟩,⟨(R (R Z1439 u20 20) u60 60),Z5118,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5515,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z2971,Z6530,Z2971,Z2971⟩⟩,⟨⟨Z883,Z4825,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5221,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2475,Z5648,Z2475,Z2475⟩,⟨Z3202,(R (R Z6768 u4 4) u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z284,Z3503,Z6981,Z284⟩,⟨Z1182,(R (R Z4943 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5341 u20 20) u84 84),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),Z5800,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z483,Z3824,Z7663,Z483⟩,⟨Z1335,(R (R Z5057 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5423 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2855,Z6030,Z2855,Z2855⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4766,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5144,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5541,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3015,Z6656,Z3015,Z3015⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z4850,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u16 Z1623 16),Z5249,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z5679,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,(R (R Z6804 u4 4) u68 68),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u124 Z3296 124),(R (R Z6834 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z1099,(R (R Z4879 u39 39) u103 103),Z1099,Z1099⟩,⟨(R Z1736 u33 33),Z5279,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),Z5715,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3585,Z7233,Z331⟩,⟨Z1216,Z4978,Z1216,Z1216⟩,⟨Z1951,(R (R Z5367 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2773,(R (R Z5837 u39 39) u103 103),Z2773,Z2773⟩⟩,⟨⟨Z509,Z3874,Z7742,Z509⟩,⟨Z1380,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z5457,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2879,Z6212,Z2879,Z2879⟩⟩,⟨⟨Z724,(R (R Z4789 u20 20) u84 84),Z724,Z724⟩,⟨(R u29 Z1501 29),Z5176,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5583,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3082 124),(R (R Z6723 u4 4) u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,(R (R Z6854 u4 4) u68 68),(R u1 Z104 1)⟩,⟨Z1131,Z4909,Z1131,Z1131⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z5733,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3647,Z7376,(R u16 Z362 16)⟩,⟨(R Z1248 u84 84),Z5008,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2030,(R (R Z5385 u20 20) u84 84),Z2030,Z2030⟩,⟨(R Z2810 u39 39),(R (R Z5966 u4 4) u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z546,(R (R Z4735 u20 20) u84 84),Z7790,Z546⟩,⟨Z1407,Z5101,Z1407,Z1407⟩,⟨Z2241,(R (R Z5486 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z786 16),Z4809,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1533 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6752 u4 4) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z247,Z3462,(R (R Z6879 u4 4) u68 68),Z247⟩,⟨Z1154,(R (R Z4929 u39 39) u103 103),Z1154,Z1154⟩,⟨(R u44 Z1823 44),(R (R Z5326 u20 20) u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2659 124),Z5759,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7644,(R u1 Z408 1)⟩,⟨(R Z1304 u81 81),(R (R Z5032 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2074,(R (R Z5404 u20 20) u84 84),Z2074,Z2074⟩,⟨Z2842,(R (R Z6006 u4 4) u68 68),Z2842,Z2842⟩⟩,⟨⟨Z565,(R (R Z4752 u20 20) u84 84),Z565,Z565⟩,⟨Z1445,Z5129,Z1445,Z1445⟩,⟨(R u45 Z2305 45),Z5525,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2976 124),Z6554,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4830 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1580 93),Z5228,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),Z5654,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3207,(R (R Z6773 u4 4) u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z288,Z3528,Z7011,Z288⟩,⟨Z1193,(R (R Z4947 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u45 Z1879 45),(R (R Z5345 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,Z5806,Z2742,Z2742⟩⟩,⟨⟨Z491,Z3830,Z7674,Z491⟩,⟨Z1344,Z5062,Z1344,Z1344⟩,⟨(R u44 Z2150 44),Z5432,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2862,Z6072,Z2862,Z2862⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4770,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5555,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),Z6672,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z4855,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1628,Z5256,Z1628,Z1628⟩,⟨(R u49 Z2523 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3266,(R (R Z6813 u4 4) u68 68),Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3274,(R (R Z6820 u4 4) u68 68),(R u1 Z9 1)⟩,⟨Z1042,Z4862,Z1042,Z1042⟩,⟨Z1654,Z5262,Z1654,Z1654⟩,⟨(R u49 Z2529 49),Z5694,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3540,Z7067,Z294⟩,⟨Z1198,Z4955,Z1198,Z1198⟩,⟨Z1924,(R (R Z5352 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2756,(R (R Z5819 u39 39) u103 103),Z2756,Z2756⟩⟩,⟨⟨Z498,Z3850,Z7684,Z498⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨Z2170,Z5441,Z2170,Z2170⟩,⟨Z2867,Z6088,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4777,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5161,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5561 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3030 124),Z6696,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3301 124),(R (R Z6842 u4 4) u68 68),(R u65 Z67 65)⟩,⟨Z1114,Z4888,Z1114,Z1114⟩,⟨Z1753,(R (R Z5286 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z5720,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3614,Z7283,Z347⟩,⟨(R Z1224 u20 20),Z4985,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1962,(R (R Z5373 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2778,Z5852,Z2778,Z2778⟩⟩,⟨⟨Z519,Z3879,Z7758,Z519⟩,⟨Z1386,(R (R Z5086 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2209,Z5463,Z2209,Z2209⟩,⟨Z2884,Z6356,Z2884,Z2884⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4795 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5183,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3091 124),(R (R Z6732 u4 4) u68 68),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,(R (R Z6861 u4 4) u68 68),(R u65 Z129 65)⟩,⟨Z1136,Z4915,Z1136,Z1136⟩,⟨Z1800,(R (R Z5313 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z5739,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3677,Z7560,(R u16 Z373 16)⟩,⟨(R Z1253 u84 84),Z5014,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2046,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z2046,Z2046⟩,⟨Z2822,(R (R Z5980 u4 4) u68 68),Z2822,Z2822⟩⟩,⟨⟨Z554,Z4740,Z7808,Z554⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨(R u44 Z2249 44),Z5497,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2946,Z6476,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z791 16),Z4815,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1553,(R (R Z5207 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2435,Z5632,Z2435,Z2435⟩,⟨Z3169,(R (R Z6759 u4 4) u68 68),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z270,Z3489,Z6905,Z270⟩,⟨Z1169,Z4935,Z1169,Z1169⟩,⟨(R u44 Z1832 44),(R (R Z5333 u20 20) u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2671 124),(R (R Z5789 u39 39) u103 103),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3795,Z7654,(R u65 Z447 65)⟩,⟨Z1316,Z5043,Z1316,Z1316⟩,⟨(R Z2079 u103 103),(R (R Z5411 u20 20) u84 84),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2847,(R (R Z6016 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z577 16),Z4757,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1455 124),Z5137,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z5533,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),Z6600,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4840,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z5236,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5661,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3233,(R (R Z6794 u4 4) u68 68),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,(R (R Z6825 u4 4) u68 68),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4869,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1658 u80 80),Z5267,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),Z5703,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3564,Z7113,Z298⟩,⟨Z1203,Z4960,Z1203,Z1203⟩,⟨Z1936,(R (R Z5359 u20 20) u84 84),Z1936,Z1936⟩,⟨Z2762,(R (R Z5824 u39 39) u103 103),Z2762,Z2762⟩⟩,⟨⟨Z502,Z3855,Z7707,Z502⟩,⟨Z1356,(R (R Z5073 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2180,Z5448,Z2180,Z2180⟩,⟨Z2871,Z6152,Z2871,Z2871⟩⟩,⟨⟨Z714,Z4782,Z714,Z714⟩,⟨(R u93 Z1494 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z5566,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3034 124),(R (R Z6714 u4 4) u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3305,(R (R Z6846 u4 4) u68 68),(R u65 Z71 65)⟩,⟨Z1119,Z4900,Z1119,Z1119⟩,⟨Z1757,(R (R Z5291 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3620,Z7290,(R Z351 u103 103)⟩,⟨Z1235,(R (R Z4994 u39 39) u103 103),Z1235,Z1235⟩,⟨Z1969,(R (R Z5377 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2783,Z5871,Z2783,Z2783⟩⟩,⟨⟨Z536,Z3883,Z7765,Z536⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨Z2233,Z5475,Z2233,Z2233⟩,⟨Z2888,Z6392,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z779 16),Z4800,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1510 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3100 124),(R (R Z6738 u4 4) u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3413,(R (R Z6872 u4 4) u68 68),(R u1 Z195 1)⟩,⟨Z1142,Z4920,Z1142,Z1142⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5318 u20 20) u84 84),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2628,Z5745,Z2628,Z2628⟩⟩,⟨⟨Z395,Z3729,Z7633,Z395⟩,⟨(R u29 Z1261 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z2067,Z2067⟩,⟨Z2835,(R (R Z5988 u4 4) u68 68),Z2835,Z2835⟩⟩,⟨⟨Z558,Z4744,Z7836,Z558⟩,⟨Z1419,Z5114,Z1419,Z1419⟩,⟨(R u44 Z2257 44),Z5505,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z2967 u60 60),Z6512,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z795 16),Z4821,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1557 29),Z5215,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5639,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3183,(R (R Z6763 u4 4) u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z281,Z3496,Z6927,Z281⟩,⟨Z1178,(R (R Z4940 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1850,(R (R Z5338 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z3814,Z7659,Z472⟩,⟨Z1330,Z5052,Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z5419,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R (R Z6024 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z594,Z4761,Z594,Z594⟩,⟨(R u29 Z1469 29),Z5141,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z5537,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨Z936,Z4847,Z936,Z936⟩,⟨(R u93 Z1595 93),Z5245,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3242,(R (R Z6801 u4 4) u68 68),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3293,(R (R Z6829 u4 4) u68 68),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1088 93),(R (R Z4876 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1730,Z5275,Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z5710,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3574,Z7169,(R Z323 u39 39)⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨Z1947,(R (R Z5364 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2769,(R (R Z5830 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨Z506,Z3866,Z7735,Z506⟩,⟨Z1360,(R (R Z5077 u20 20) u84 84),Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z5454,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2876,Z6184,Z2876,Z2876⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4786 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5575,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,(R (R Z6720 u4 4) u68 68),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3309 124),(R (R Z6851 u4 4) u68 68),(R u1 Z101 1)⟩,⟨Z1124,Z4906,Z1124,Z1124⟩,⟨(R Z1761 u97 97),Z5299,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2591 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z3641,Z7348,Z356⟩,⟨Z1242,Z5005,Z1242,Z1242⟩,⟨Z1974,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1974,Z1974⟩,⟨Z2787,(R (R Z5960 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z543,Z3889,Z7783,Z543⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨(R Z2238 u108 108),(R (R Z5481 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u49 Z2895 49),Z6429,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z783 16),Z4804,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z5621,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6745 u4 4) u68 68),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3456,(R (R Z6876 u4 4) u68 68),(R u65 Z232 65)⟩,⟨Z1146,Z4924,Z1146,Z1146⟩,⟨Z1819,(R (R Z5322 u20 20) u84 84),Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),Z5752,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z403 u80 80),Z3756,Z7639,(R Z403 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,(R (R Z5401 u20 20) u84 84),Z2071,Z2071⟩,⟨(R Z2839 u103 103),(R (R Z5996 u4 4) u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z562,Z4749,Z7847,Z562⟩,⟨Z1440,(R (R Z5119 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z5520,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2972 u60 60),Z6540,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z4826,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),Z5223,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),Z5649,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3203,(R (R Z6769 u4 4) u68 68),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z285,Z3505,Z6982,Z285⟩,⟨Z1183,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z1183,Z1183⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5342 u20 20) u84 84),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),Z5801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,Z3826,Z7664,Z486⟩,⟨Z1336,Z5058,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5425,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,Z6046,Z2856,Z2856⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4767,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1477 29),Z5146,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z5543 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4851 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1624,(R (R Z5250 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2515 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3261,(R (R Z6805 u4 4) u68 68),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u124 Z3297 124),(R (R Z6835 u4 4) u68 68),(R u1 Z43 1)⟩,⟨Z1101,(R (R Z4881 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1737 u33 33),Z5281,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2557 113),Z5716,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3589,Z7234,Z332⟩,⟨Z1217,Z4980,Z1217,Z1217⟩,⟨Z1954,(R (R Z5368 u20 20) u84 84),Z1954,Z1954⟩,⟨Z2774,Z5841,Z2774,Z2774⟩⟩,⟨⟨Z510,Z3875,Z7743,Z510⟩,⟨Z1382,(R (R Z5081 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2189,Z5458,Z2189,Z2189⟩,⟨Z2880,Z6218,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4790 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1502 29),Z5177,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z5586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3083 124),(R (R Z6725 u4 4) u68 68),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3324,(R (R Z6855 u4 4) u68 68),(R u65 Z125 65)⟩,⟨Z1132,Z4910,Z1132,Z1132⟩,⟨(R (R Z1786 u33 33) u39 39),Z5305,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z5734,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z363,Z3649,Z7391,Z363⟩,⟨(R Z1249 u84 84),Z5010,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2042,(R (R Z5386 u20 20) u84 84),Z2042,Z2042⟩,⟨Z2815,(R (R Z5968 u4 4) u68 68),Z2815,Z2815⟩⟩,⟨⟨Z547,Z4736,Z7793,Z547⟩,⟨Z1408,Z5103,Z1408,Z1408⟩,⟨(R u44 Z2243 44),(R (R Z5487 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4811,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6753 u4 4) u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z261,Z3463,(R (R Z6880 u4 4) u68 68),Z261⟩,⟨Z1155,Z4930,Z1155,Z1155⟩,⟨Z1824,(R (R Z5329 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2660,(R (R Z5761 u39 39) u103 103),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3769,Z7646,(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5034 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2075,(R (R Z5406 u20 20) u84 84),Z2075,Z2075⟩,⟨Z2843,(R (R Z6008 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u44 Z569 44),Z4753,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1446 124),(R (R Z5130 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2309 45),Z5526,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2979,Z6556,Z2979,Z2979⟩⟩,⟨⟨Z926,Z4831,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5655 u39 39) u103 103),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3208,(R (R Z6774 u4 4) u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z289,Z3530,Z7015,Z289⟩,⟨Z1194,(R (R Z4948 u20 20) u84 84),Z1194,Z1194⟩,⟨(R u109 Z1905 109),(R (R Z5346 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z5812,Z2748,Z2748⟩⟩,⟨⟨Z492,Z3842,Z7676,Z492⟩,⟨Z1345,Z5064,Z1345,Z1345⟩,⟨(R u44 Z2151 44),Z5433,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2863,Z6080,Z2863,Z2863⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4771,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5150,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5557,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3024 u60 60),Z6676,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z4857,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1637,Z5257,Z1637,Z1637⟩,⟨(R u49 Z2524 49),(R (R Z5685 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3267,(R (R Z6816 u4 4) u68 68),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3278,(R (R Z6821 u4 4) u68 68),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u29 Z1044 29),Z4866,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),Z5263,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z5696,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3545,Z7106,Z295⟩,⟨Z1199,Z4956,Z1199,Z1199⟩,⟨Z1930,(R (R Z5354 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2757,(R (R Z5821 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨Z499,Z3852,Z7689,Z499⟩,⟨Z1353,Z5069,Z1353,Z1353⟩,⟨Z2171,Z5443,Z2171,Z2171⟩,⟨Z2868,Z6114,Z2868,Z2868⟩⟩,⟨⟨Z671,Z4778,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5163,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R Z5562 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3031 124),Z6697,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3302 124),(R (R Z6843 u4 4) u68 68),(R u65 Z68 65)⟩,⟨Z1116,Z4890,Z1116,Z1116⟩,⟨Z1754,(R (R Z5287 u39 39) u103 103),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z5721,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3615,Z7284,(R Z348 u103 103)⟩,⟨Z1229,Z4987,Z1229,Z1229⟩,⟨Z1963,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1963,Z1963⟩,⟨Z2780,Z5858,Z2780,Z2780⟩⟩,⟨⟨Z522,Z3880,Z7759,Z522⟩,⟨Z1389,(R (R Z5087 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2229,Z5464,Z2229,Z2229⟩,⟨Z2885,Z6382,Z2885,Z2885⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4797 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5188,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5604,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3093 124),(R (R Z6735 u4 4) u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R (R Z6862 u4 4) u68 68),(R u65 Z130 65)⟩,⟨Z1137,Z4916,Z1137,Z1137⟩,⟨Z1801,(R (R Z5314 u20 20) u84 84),Z1801,Z1801⟩,⟨(R u113 Z2616 113),Z5741,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3708,Z7567,Z382⟩,⟨Z1254,Z5017,Z1254,Z1254⟩,⟨Z2047,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z2047,Z2047⟩,⟨Z2828,(R (R Z5982 u4 4) u68 68),Z2828,Z2828⟩⟩,⟨⟨Z555,Z4741,Z7811,Z555⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨(R u44 Z2251 44),Z5498,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2953,Z6480,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z792 16),Z4817,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1554 29),Z5209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z5634,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3180,(R (R Z6760 u4 4) u68 68),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z275,Z3491,Z6909,Z275⟩,⟨Z1172,Z4936,Z1172,Z1172⟩,⟨(R u44 Z1835 44),(R (R Z5334 u20 20) u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2677 u84 84),(R (R Z5790 u39 39) u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z455,Z3810,Z7655,Z455⟩,⟨Z1321,Z5045,Z1321,Z1321⟩,⟨(R Z2080 u103 103),(R (R Z5413 u20 20) u84 84),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2849,(R (R Z6018 u4 4) u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4758,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1458 124),Z5138,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R (R Z5534 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),Z6608,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4841 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z5238,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z5662,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3234,(R (R Z6796 u4 4) u68 68),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3287 u60 60),(R (R Z6826 u4 4) u68 68),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4872,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z5704,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3566,Z7114,Z299⟩,⟨Z1204,Z4962,Z1204,Z1204⟩,⟨Z1937,(R (R Z5361 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2763,(R (R Z5826 u39 39) u103 103),Z2763,Z2763⟩⟩,⟨⟨Z503,Z3856,Z7726,Z503⟩,⟨Z1357,(R (R Z5074 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2182,Z5450,Z2182,Z2182⟩,⟨Z2872,Z6154,Z2872,Z2872⟩⟩,⟨⟨Z715,Z4783,Z715,Z715⟩,⟨(R u93 Z1495 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5570,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3035 124),(R (R Z6715 u4 4) u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3306,(R (R Z6847 u4 4) u68 68),(R Z87 u68 68)⟩,⟨Z1120,Z4903,Z1120,Z1120⟩,⟨Z1758,Z5294,Z1758,Z1758⟩,⟨(R u49 Z2588 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3633,Z7334,(R Z352 u103 103)⟩,⟨Z1236,Z4996,Z1236,Z1236⟩,⟨Z1971,(R (R Z5378 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2784,(R (R Z5954 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z539,Z3884,Z7770,Z539⟩,⟨Z1395,Z5092,Z1395,Z1395⟩,⟨Z2235,Z5476,Z2235,Z2235⟩,⟨Z2889,Z6404,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z780 16),Z4801,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5610,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z6740 u4 4) u68 68),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3427,(R (R Z6873 u4 4) u68 68),(R u65 Z221 65)⟩,⟨Z1143,(R (R Z4921 u20 20) u84 84),Z1143,Z1143⟩,⟨(R Z1815 u97 97),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2649 u60 60),Z5746,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3730,Z7634,(R (R Z400 u68 68) u80 80)⟩,⟨(R u93 Z1281 93),Z5022,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,(R (R Z5397 u20 20) u84 84),Z2068,Z2068⟩,⟨(R Z2836 u103 103),(R (R Z5990 u4 4) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z559,Z4745,Z7839,Z559⟩,⟨Z1425,Z5116,Z1425,Z1425⟩,⟨(R u44 Z2260 44),Z5508,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z2969 u60 60),Z6516,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4822,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z5218,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2455 16),Z5641,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3195,(R (R Z6766 u4 4) u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z282,Z3498,Z6948,Z282⟩,⟨Z1180,(R (R Z4941 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1856,(R (R Z5339 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z5796,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z3818,Z7661,Z475⟩,⟨Z1332,Z5053,Z1332,Z1332⟩,⟨(R u109 Z2115 109),Z5421,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,(R (R Z6026 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4763,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1470 29),Z5142,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z5538,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z6624,Z2997,Z2997⟩⟩,⟨⟨Z954,Z4848,Z954,Z954⟩,⟨Z1604,Z5246,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z5674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3258,(R (R Z6802 u4 4) u68 68),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3294,(R (R Z6830 u4 4) u68 68),Z35⟩,⟨(R Z1091 u81 81),(R (R Z4877 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1733 u33 33),(R (R Z5277 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2554 113),Z5711,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3575,Z7203,Z328⟩,⟨Z1211,(R (R Z4971 u39 39) u103 103),Z1211,Z1211⟩,⟨Z1948,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1948,Z1948⟩,⟨Z2771,(R (R Z5833 u39 39) u103 103),Z2771,Z2771⟩⟩,⟨⟨Z507,Z3868,Z7736,Z507⟩,⟨Z1368,(R (R Z5078 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5455,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2877,Z6200,Z2877,Z2877⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4787 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z5172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5576,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3079 124),(R (R Z6721 u4 4) u68 68),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3310,(R (R Z6852 u4 4) u68 68),(R u1 Z102 1)⟩,⟨Z1125,Z4907,Z1125,Z1125⟩,⟨(R Z1762 u97 97),Z5301,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3642,Z7352,Z357⟩,⟨Z1243,Z5006,Z1243,Z1243⟩,⟨Z1975,(R (R Z5383 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2796,(R (R Z5962 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z544,Z4733,Z7786,Z544⟩,⟨Z1403,Z5098,Z1403,Z1403⟩,⟨(R Z2239 u108 108),(R (R Z5482 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4805 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5623,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6748 u4 4) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3458,(R (R Z6877 u4 4) u68 68),(R u65 Z233 65)⟩,⟨Z1147,Z4926,Z1147,Z1147⟩,⟨(R u44 Z1820 44),(R (R Z5323 u20 20) u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z5753 u39 39) u103 103),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3763,Z7642,(R (R Z404 u68 68) u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2072,(R (R Z5402 u20 20) u84 84),Z2072,Z2072⟩,⟨Z2840,(R (R Z5998 u4 4) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z563,Z4750,Z7850,Z563⟩,⟨Z1442,Z5126,Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z5521,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2973 124),Z6548,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4827,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z5226,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5652,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3205,(R (R Z6770 u4 4) u68 68),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z286,Z3506,Z6984,Z286⟩,⟨Z1184,(R (R Z4945 u20 20) u84 84),Z1184,Z1184⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5343 u20 20) u84 84),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2731,Z5803,Z2731,Z2731⟩⟩,⟨⟨Z488,Z3827,Z7666,Z488⟩,⟨Z1341,Z5059,Z1341,Z1341⟩,⟨(R Z2133 u97 97),Z5427,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2858,Z6048,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4768 u20 20) u84 84),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1483 29),Z5147,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3020 u60 60),Z6664,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z979,Z4852,Z979,Z979⟩,⟨(R u16 Z1625 16),Z5251,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5681 u39 39) u103 103),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3263,(R (R Z6806 u4 4) u68 68),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3298,(R (R Z6838 u4 4) u68 68),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z4882 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z3591,Z7247,Z334⟩,⟨Z1221,Z4981,Z1221,Z1221⟩,⟨Z1956,(R (R Z5369 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2775,Z5842,Z2775,Z2775⟩⟩,⟨⟨Z511,Z3876,Z7747,Z511⟩,⟨Z1383,(R (R Z5082 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u44 Z2197 44),Z5459,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2881,Z6220,Z2881,Z2881⟩⟩,⟨⟨Z750,(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),Z750,Z750⟩,⟨(R u29 Z1503 29),Z5179,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3085 124),(R (R Z6726 u4 4) u68 68),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R (R Z6857 u4 4) u68 68),(R u65 Z126 65)⟩,⟨Z1133,Z4911,Z1133,Z1133⟩,⟨(R (R Z1788 u33 33) u39 39),Z5308,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z5736,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3651,Z7501,(R u16 Z367 16)⟩,⟨(R Z1250 u84 84),Z5011,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2043,(R (R Z5388 u20 20) u84 84),Z2043,Z2043⟩,⟨Z2817,(R (R Z5974 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨Z548,Z4737,Z7796,Z548⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨(R u44 Z2244 44),Z5488,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u113 Z2934 113),Z6452,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z788 16),Z4812,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1535 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6754 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z262,Z3464,(R (R Z6882 u4 4) u68 68),Z262⟩,⟨Z1158,Z4931,Z1158,Z1158⟩,⟨(R u44 Z1826 44),(R (R Z5330 u20 20) u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2662 124),(R (R Z5763 u39 39) u103 103),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,Z7647,(R u65 Z440 65)⟩,⟨Z1309,(R (R Z5035 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2076,(R (R Z5407 u20 20) u84 84),Z2076,Z2076⟩,⟨Z2844,(R (R Z6010 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z571 16),Z4754,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1449 124),Z5131,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2310 45),Z5528,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2983 124),Z6572,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z927,Z4834,Z927,Z927⟩,⟨(R u93 Z1582 93),Z5231,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5656,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3209,(R (R Z6775 u4 4) u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z290,Z3531,Z7027,Z290⟩,⟨Z1195,(R (R Z4950 u20 20) u84 84),Z1195,Z1195⟩,⟨(R u109 Z1906 109),(R (R Z5347 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z5813,Z2749,Z2749⟩⟩,⟨⟨Z495,Z3843,Z7677,Z495⟩,⟨Z1347,(R (R Z5065 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u44 Z2152 44),Z5434,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2864,Z6082,Z2864,Z2864⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4773,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5156,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3026 124),Z6680,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z4858,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1639,Z5259,Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3268,(R (R Z6817 u4 4) u68 68),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3279,(R (R Z6823 u4 4) u68 68),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z4867,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1656 u80 80),Z5264,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),Z5697,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3546,Z7107,Z296⟩,⟨Z1200,(R (R Z4958 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1931,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1931,Z1931⟩,⟨Z2758,(R (R Z5822 u39 39) u103 103),Z2758,Z2758⟩⟩,⟨⟨Z500,Z3853,Z7692,Z500⟩,⟨Z1354,Z5071,Z1354,Z1354⟩,⟨Z2172,Z5445,Z2172,Z2172⟩,⟨Z2869,Z6118,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z682 16),Z4779,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1492 93),Z5164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R (R Z5564 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3032 124),Z6712,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3303 124),(R (R Z6844 u4 4) u68 68),(R u65 Z69 65)⟩,⟨Z1117,Z4896,Z1117,Z1117⟩,⟨Z1755,(R (R Z5288 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z5723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3617,Z7286,(R Z349 u103 103)⟩,⟨Z1230,Z4991,Z1230,Z1230⟩,⟨Z1966,(R (R Z5375 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2781,Z5859,Z2781,Z2781⟩⟩,⟨⟨Z530,Z3881,Z7760,Z530⟩,⟨Z1390,Z5088,Z1390,Z1390⟩,⟨Z2230,(R (R Z5473 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2886,Z6384,Z2886,Z2886⟩⟩,⟨⟨Z776,(R (R Z4798 u20 20) u84 84),Z776,Z776⟩,⟨(R u29 Z1508 29),Z5189,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,Z5606,Z2381,Z2381⟩,⟨(R u124 Z3096 124),(R (R Z6736 u4 4) u68 68),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3375,(R (R Z6869 u4 4) u68 68),(R Z139 u68 68)⟩,⟨Z1139,Z4917,Z1139,Z1139⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5316 u20 20) u84 84),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z5742,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3710,Z7577,Z383⟩,⟨(R u29 Z1255 29),Z5019,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z2049,Z2049⟩,⟨Z2831,(R (R Z5984 u4 4) u68 68),Z2831,Z2831⟩⟩,⟨⟨Z556,Z4742,Z7814,Z556⟩,⟨Z1414,Z5111,Z1414,Z1414⟩,⟨(R u44 Z2253 44),Z5501,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2964,Z6484,Z2964,Z2964⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4818 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1555 29),Z5213,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2452 44),Z5636,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3181,(R (R Z6761 u4 4) u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z276,Z3493,Z6912,Z276⟩,⟨Z1175,(R (R Z4937 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1845,(R (R Z5335 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2681,(R (R Z5792 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3811,Z7656,Z459⟩,⟨Z1322,Z5046,Z1322,Z1322⟩,⟨(R Z2081 u103 103),(R (R Z5414 u20 20) u84 84),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2850,(R (R Z6020 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u44 Z581 44),Z4759,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1460 u84 84),Z5139,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z5535,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2988 124),Z6612,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z4842,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5664 u39 39) u103 103),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3235,(R (R Z6797 u4 4) u68 68),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3291 124),(R (R Z6827 u4 4) u68 68),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4874,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R (R Z5269 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z5707,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3568,Z7117,Z300⟩,⟨Z1205,Z4965,Z1205,Z1205⟩,⟨Z1940,(R (R Z5362 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2764,(R (R Z5827 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨Z504,Z3857,Z7729,Z504⟩,⟨Z1358,(R (R Z5075 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z5452,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2873,Z6156,Z2873,Z2873⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4784 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z5571,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3041,(R (R Z6718 u4 4) u68 68),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3307 124),(R (R Z6848 u4 4) u68 68),Z88⟩,⟨Z1121,Z4904,Z1121,Z1121⟩,⟨(R Z1759 u97 97),Z5296,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2589 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z3637,Z7338,Z353⟩,⟨Z1237,Z4998,Z1237,Z1237⟩,⟨Z1972,(R (R Z5380 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2785,(R (R Z5956 u4 4) u68 68),Z2785,Z2785⟩⟩,⟨⟨Z541,Z3885,Z7775,Z541⟩,⟨Z1396,Z5093,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z5479,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2891,Z6420,Z2891,Z2891⟩⟩,⟨⟨(R u16 Z781 16),Z4802,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6743 u4 4) u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3452,(R (R Z6874 u4 4) u68 68),(R u65 Z226 65)⟩,⟨Z1144,Z4922,Z1144,Z1144⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5320 u20 20) u84 84),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5748,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3733,Z7635,(R (R Z401 u68 68) u80 80)⟩,⟨(R u93 Z1286 93),Z5025,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,(R (R Z5398 u20 20) u84 84),Z2069,Z2069⟩,⟨(R Z2837 u103 103),(R (R Z5992 u4 4) u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z560,Z4746,Z7843,Z560⟩,⟨(R (R Z1437 u20 20) u60 60),Z5117,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5513 u39 39) u103 103),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z2970 u60 60),Z6520,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4824,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1565 29),Z5220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,Z5642,Z2469,Z2469⟩,⟨Z3198,(R (R Z6767 u4 4) u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z283,Z3501,Z6971,Z283⟩,⟨Z1181,(R (R Z4942 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z1865 u108 108),(R (R Z5340 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),Z5798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3823,Z7662,Z478⟩,⟨Z1333,Z5056,Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z5422,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2854,(R (R Z6028 u4 4) u68 68),Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4764,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5540,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,Z6625,Z2999,Z2999⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z4849,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5678,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3259,(R (R Z6803 u4 4) u68 68),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u124 Z3295 124),(R (R Z6831 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z4878 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1735 u33 33),Z5278,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),Z5713,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,Z3581,Z7224,Z329⟩,⟨Z1215,Z4973,Z1215,Z1215⟩,⟨Z1950,(R (R Z5366 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2772,(R (R Z5834 u39 39) u103 103),Z2772,Z2772⟩⟩,⟨⟨Z508,Z3873,Z7740,Z508⟩,⟨Z1369,(R (R Z5079 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2187,(R (R Z5456 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2878,Z6204,Z2878,Z2878⟩⟩,⟨⟨Z722,(R (R Z4788 u20 20) u84 84),Z722,Z722⟩,⟨Z1500,Z5174,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z5582,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3080 124),(R (R Z6722 u4 4) u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3314,(R (R Z6853 u4 4) u68 68),(R u1 Z103 1)⟩,⟨Z1128,Z4908,Z1128,Z1128⟩,⟨(R Z1763 u97 97),Z5302,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2603 113),Z5732,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3645,Z7369,(R u16 Z361 16)⟩,⟨Z1247,Z5007,Z1247,Z1247⟩,⟨Z1976,(R (R Z5384 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2805,(R (R Z5964 u4 4) u68 68),Z2805,Z2805⟩⟩,⟨⟨Z545,Z4734,Z7787,Z545⟩,⟨Z1406,Z5100,Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R (R Z5484 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z785 16),Z4806,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z5624,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6750 u4 4) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z244,Z3460,(R (R Z6878 u4 4) u68 68),Z244⟩,⟨Z1148,Z4928,Z1148,Z1148⟩,⟨Z1821,(R (R Z5325 u20 20) u84 84),Z1821,Z1821⟩,⟨(R (R Z2654 u20 20) u60 60),Z5754,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3765,Z7643,(R (R Z405 u68 68) u80 80)⟩,⟨(R u93 Z1299 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,(R (R Z5403 u20 20) u84 84),Z2073,Z2073⟩,⟨Z2841,(R (R Z6000 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨Z564,Z4751,Z564,Z564⟩,⟨(R u124 Z1443 124),Z5127,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2975 124),Z6552,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z4829,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5653,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3206,(R (R Z6771 u4 4) u68 68),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z287,Z3527,Z6987,Z287⟩,⟨Z1190,(R (R Z4946 u20 20) u84 84),Z1190,Z1190⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2734,Z5805,Z2734,Z2734⟩⟩,⟨⟨Z489,Z3829,Z7673,Z489⟩,⟨Z1343,Z5060,Z1343,Z1343⟩,⟨Z2136,Z5430,Z2136,Z2136⟩,⟨Z2859,Z6056,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4769,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5148,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5553,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3022 u60 60),Z6668,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z980,Z4854,Z980,Z980⟩,⟨(R u16 Z1626 16),Z5254,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2522,(R (R Z5682 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3264,(R (R Z6809 u4 4) u68 68),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3299,(R (R Z6839 u4 4) u68 68),(R u1 Z45 1)⟩,⟨Z1108,Z4885,Z1108,Z1108⟩,⟨Z1751,Z5284,Z1751,Z1751⟩,⟨Z2575,Z5718,Z2575,Z2575⟩⟩,⟨⟨Z340,Z3596,Z7249,Z340⟩,⟨(R Z1222 u20 20),Z4982,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1960,(R (R Z5371 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2776,Z5848,Z2776,Z2776⟩⟩,⟨⟨Z512,Z3877,Z7754,Z512⟩,⟨Z1384,(R (R Z5083 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u44 Z2198 44),Z5460,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2882,Z6228,Z2882,Z2882⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4792 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),Z5181,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z5594,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3087 124),(R (R Z6727 u4 4) u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,(R (R Z6858 u4 4) u68 68),(R u65 Z127 65)⟩,⟨Z1134,(R (R Z4913 u39 39) u103 103),Z1134,Z1134⟩,⟨(R Z1789 u33 33),Z5309,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2613 113),Z5737,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3672,Z7511,(R u16 Z368 16)⟩,⟨Z1251,Z5012,Z1251,Z1251⟩,⟨Z2044,(R (R Z5389 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2818,(R (R Z5976 u4 4) u68 68),Z2818,Z2818⟩⟩,⟨⟨Z550,Z4738,Z7803,Z550⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨(R u44 Z2246 44),Z5490,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u113 Z2939 113),Z6464,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z789 16),Z4813,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6756 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z263,Z3465,(R (R Z6883 u4 4) u68 68),Z263⟩,⟨Z1161,Z4932,Z1161,Z1161⟩,⟨(R u44 Z1829 44),(R (R Z5331 u20 20) u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2665 124),(R (R Z5764 u39 39) u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,Z7648,(R u65 Z441 65)⟩,⟨Z1311,Z5038,Z1311,Z1311⟩,⟨(R Z2077 u103 103),(R (R Z5408 u20 20) u84 84),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2845,(R (R Z6012 u4 4) u68 68),Z2845,Z2845⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4755,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1451,Z5132,Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z5530,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2984 124),Z6588,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z928,Z4836,Z928,Z928⟩,⟨(R u93 Z1583 93),Z5233,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5657,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R (R Z6777 u4 4) u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z291,Z3533,Z7030,Z291⟩,⟨Z1196,(R (R Z4951 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u109 Z1917 109),(R (R Z5348 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,Z5816,Z2750,Z2750⟩⟩,⟨⟨Z496,Z3847,Z7678,Z496⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨Z2156,(R (R Z5435 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2865,Z6084,Z2865,Z2865⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4775,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z5559 u39 39) u103 103),Z2329,Z2329⟩,⟨(R u124 Z3028 124),Z6688,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z4859,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1650,(R (R Z5260 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u49 Z2526 49),Z5687,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3272,(R (R Z6818 u4 4) u68 68),Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36638 ok36638)
