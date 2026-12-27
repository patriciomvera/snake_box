import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s33773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7674737344151785357360) (lf 155653)) (node (lf 128104447402149) (lf 7895981168451274506268) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 8265042160611307880494) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 16846225592) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 1134993975838007326) (lf 13490004101) (lf 13490004101)) (node (lf 61026049777679) (lf 954855490583167006) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 9298122883533751631926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040730801) (lf 7231799291609604079624) (lf 16040730801) (lf 16040730801))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9298167906335885885470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 1144037459110920270) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1148555360443547838) (lf 936849886958714892) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551816850382935736334) (lf 1144026466477916236) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045)) (node (lf 3457327) (lf 882806691967041556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 878296495806578716) (lf 936857586492899398) (lf 1597587)) (node (lf 6789194545579406164104) (lf 7896017197248293535772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789314) (lf 9298122879135705120814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1049465172316979368) (lf 1130517868967493702) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167620109) (lf 123156577935456) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651750) (lf 7084333437505344225310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 9371864829330008408128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 134152767733768) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 918839882200670272) (lf 14295670933) (lf 14295670933)) (node (lf 135801968320663) (lf 1008901985317683246) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 698140414741495816) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 1098992667683586060) (lf 3260675) (lf 3260675))) (node (node (lf 1843393) (lf 1135023665269669972) (lf 1843393) (lf 1843393)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431)) (node (lf 3440961) (lf 1044943975268007958) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 954848888547205148) (lf 1098992671441682500) (lf 13221568645)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 918833285265195060) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 138004683096174) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 819741998834958366) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448841) (lf 918844280381472840) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421719) (lf 1062977064535949320) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429905047) (lf 1135012667535679552) (lf 14429905047) (lf 14429905047)) (node (lf 516157) (lf 1144019869743693888) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1071941932593037320) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 1098969578073276430) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 1144052852273938499) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 7305793448880598712356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 7896161312436369653788) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1098955284019249160) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435940877) (lf 900827139535339566) (lf 5435940877) (lf 5435940877)) (node (lf 29140480991253) (lf 7822338308443889827870) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1135019264605536332) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 7674521151578461880332) (lf 2056435) (lf 2056435))) (node (node (lf 221195) (lf 1135017068199903304) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 1135024765116842070) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 936833944040112140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 8707745986390446866446) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 900812294920405020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 7527091332868290822190) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130517867491098672) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1107994371796025392) (lf 1138821)) (node (lf 101716168335497) (lf 6715398554930970476572) (lf 101716168335497) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 8265060175009817395246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 16510287995) (lf 15638257831) (lf 15638257831))) (node (node (lf 80396297311661228071944203) (lf 107213927809068) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122137102) (lf 1144006674933071902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 7527172407557188288576) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638077617) (lf 7674593206973476683784) (lf 15638077617) (lf 15638077617))) (node (node (lf 46732801187861) (lf 1144013269854871604) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 810742502201393196) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 9298167936022699835476) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523849825) (lf 135252279394316) (lf 8523849825) (lf 8523849825))) (node (node (lf 86441664369572064459407374) (lf 117658683621454) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 7379517379178834346028) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 1130517865209397262) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7674584207470803320854) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 127557308973136) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 7379517370382741323804) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575395639430) (lf 9372080992216517935150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 138551552704636) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1135012667535769664) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576181) (lf 8707745983091911983112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 107215269249088) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008905283852566580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794711) (lf 101165472743432) (lf 794711) (lf 794711)) (node (lf 3449251) (lf 134155988992012) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 1008923975214694486) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 9371846803936382615596) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130534358420930582) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 135256306008086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 1008913529384468508) (lf 8707800060372300988486) (lf 11074183301)) (node (lf 26941055082509) (lf 9298059818845317169180) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 963869282075787316) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484325) (lf 134156257550444) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 963864884029186092) (lf 5301985295) (lf 5301985295)) (node (lf 864788446912544936) (lf 7527136360068471586846) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027432137) (lf 963880277192065096) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 6493893502061884063756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551422750854) (lf 1144021520621748288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 1135017068535447624) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 7674638246268285353998) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 6641539521041959993372) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 138004279902246) (lf 1876131) (lf 1876131)) (node (lf 3408207) (lf 1044949473765752868) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 8265105201110486532124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 8265042165009354391606) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 6493893499862860808200) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288440841) (lf 95662746656814) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740197) (lf 954849988058923038) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 8265105227498765598796) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664527037) (lf 7674584201973245181964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269899) (lf 1144024264971190339) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1144052855092527228) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130533258238197772) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 1044949472289357838) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 963862689703706652) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 9371765740242601426990) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130533260654116912) (lf 15906709733) (lf 15906709733)) (node (lf 3309923) (lf 1108015261846175782) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1099009162774167600) (lf 1138823)) (node (lf 128104984289445) (lf 783712102304301084) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 963865983540903982) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130512371275055172) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 105564391891008) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 7084324430306089467934) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 8265042170506912530496) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723101360) (lf 7674638242969750470664) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12147925139) (lf 1008906383028650038) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 94569274916908) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 9371954913417183887446) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523620417) (lf 8707745985290935238668) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302685) (lf 123158389325902) (lf 1302685) (lf 1302685)) (node (lf 12685058205) (lf 7379562415175108132908) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 1130534357884059662) (lf 6510338127) (lf 6510338127)) (node (lf 3424567) (lf 828759098526138390) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 900809546141335580) (lf 135255769415788) (lf 2483134469)) (node (lf 3020251147) (lf 9297978754052024352796) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 138004280246352) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 878297596391964716) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477615) (lf 7084360459103108497438) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465358) (lf 9298113881832055013440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 8707754990291166740488) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044682629126) (lf 963875884313002048) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719529) (lf 1008906383364194358) (lf 106115288719529) (lf 106115288719529)) (node (lf 696393) (lf 891797947497889800) (lf 696393) (lf 696393)) (node (lf 3178761) (lf 6493929531958414721038) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 1135024762163740739) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 794705) (lf 936838892849070116) (lf 794705) (lf 794705)) (node (lf 3342661) (lf 7674638258362913259556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 1144000075715338268) (lf 135256306401350) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 7896125283639350624284) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 5239505895649074839560) (lf 16980484269) (lf 16980484269))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717969971) (lf 8265006123018195828766) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 1144050111280365750) (lf 7674485122781442850828) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1515671) (lf 109956397858883) (lf 1515671) (lf 1515671)) (node (lf 1564861) (lf 1144026466813460556) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 891813890819145742) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113757855906) (lf 7822131141761518780444) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 7084360467899201519662) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 101166881308699) (lf 1892515) (lf 1892515)) (node (lf 3539285) (lf 1107999868548939812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 89620801503262) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 9371954881531346681884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 7896125297933001785398) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 7674485120582419595272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225005487863463944) (lf 1008901980485607470) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702859493557) (lf 1144001175227056158) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 9371954907919625748556) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548161054572732) (lf 1044926382410612748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020038606868) (lf 954875276826345539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 783720898397323308) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 738675560569667598) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 134155989008398) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427527) (lf 6420241642551826022428) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 7822284274044454305838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 134152230756400) (lf 16443613413) (lf 16443613413)) (node (lf 3309933) (lf 127555698294832) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204363) (lf 711654507528044572) (lf 1062957276547874884) (lf 1204363)) (node (lf 101716705222793) (lf 9371729701549977747484) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 7896161322331974303790) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 138004280148036) (lf 15638257833) (lf 15638257833))) (node (node (lf 1946263563) (lf 112161461657676) (lf 1946263563) (lf 1946263563)) (node (lf 105015105872015) (lf 7895981169550786134046) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 7822338327135587500096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 882806691161735176) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 900825489529700416) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 864786797241565230) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 794689) (lf 1098987170125365260) (lf 794689) (lf 794689))) (node (node (lf 1843359) (lf 139646433083459) (lf 1843359) (lf 1843359)) (node (lf 16980091037) (lf 7896071249239915102252) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 891797948303196180) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 1098975076168368150) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 918820090991370268) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9298023803242437673012) (lf 5436416069) (lf 5436416069)) (node (lf 13429720636300764741676) (lf 135253890130000) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 864785690951942188) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 9297969747952281223198) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 9371909865326282195008) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 1044949471886704648) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282224791) (lf 1008911880586788928) (lf 12282224791) (lf 12282224791)) (node (lf 12953526453) (lf 954868685393788992) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 127553751810056) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 1107967981234864142) (lf 3326217) (lf 3326217))) (node (node (lf 10773132750418740527108) (lf 1144037461594194016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 1008900880974069804) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1071946881670430756) (lf 843877) (lf 843877)) (node (lf 3293511) (lf 936849888569327652) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 774706001822973982) (lf 16510779624) (lf 4764803079)) (node (lf 130303739125925) (lf 963856087936253980) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 7305541231908302716936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115988614) (lf 1144021519279570988) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 6493920523659648335884) (lf 1024123) (lf 1024123))) (node (node (lf 1515657) (lf 963880284506996808) (lf 1515657) (lf 1515657)) (node (lf 2056381) (lf 139649252048974) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 101165472776204) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 135252279410702) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 9297969756748374245422) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 882802294390292528) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 7674638259462424887334) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989884648439812) (lf 1008895937332641822) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 810740302507048990) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1008906378532208694) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960209) (lf 1098956383530893320) (lf 16040960209) (lf 16040960209))) (node (node (lf 1225023082331209736) (lf 1135014320159031342) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702859460757) (lf 9371900839435329765406) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 1008923970718318670) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544365527102) (lf 7674638245168773726220) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684861581) (lf 1008918479804039244) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 9371729710346070769708) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 1130500273023090702) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 7674584206371291693076) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 9371810776238875213870) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 138001998348358) (lf 16443547813) (lf 16443547813)) (node (lf 3342703) (lf 7305793455477668479024) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 1044943977012838448) (lf 286739)) (node (lf 101716705222823) (lf 8264916049926136627228) (lf 101716705222823) (lf 101716705222823)) (node (lf 125908377247941) (lf 9298059828740921819182) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 129754721378412) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490266249) (lf 1144003926154002462) (lf 13490266249) (lf 13490266249)) (node (lf 91276186993368266130636814) (lf 963862689837924382) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 9298167919530025418806) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 7674521149379438624776) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371954882630858309662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1144052852273938510) (lf 1761367) (lf 1761367)) (node (lf 1148555359906676926) (lf 127555697999884) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 1144026463994478659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3506479) (lf 891813891221798932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 783715955829489692) (lf 127556637884486) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 8264952078723155656732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 127556637646918) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167751181) (lf 123156577386563) (lf 5167751181) (lf 5167751181)) (node (lf 8781442908838841073806) (lf 7379481342685233922078) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 954868679756595264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 7305793433487435923464) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 918841539252813888) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 1144009974139043886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167561) (lf 747682759421771784) (lf 5839167561) (lf 5839167561)) (node (lf 3293443) (lf 1107999866938327052) (lf 3293443) (lf 3293443))) (node (node (lf 123158188507292) (lf 1135023662652096579) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 900814488709169196) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 792718756635082774) (lf 17114603743) (lf 17114603743)) (node (lf 3473729) (lf 1044949472826228758) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 963856087936163868) (lf 1062977068562481220) (lf 10000375941)) (node (lf 26941055131685) (lf 7527172387765978988572) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 7896125296833490157620) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 16846323944) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080497675) (lf 94568939372588) (lf 2080497675) (lf 2080497675)) (node (lf 11879686313) (lf 8264961087021922041886) (lf 11879686313) (lf 11879686313)) (node (lf 6510223437) (lf 8265060189303468556360) (lf 6510223437) (lf 6510223437)) (node (lf 140204310421687) (lf 135255500587016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 1135014321366990912) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 918844286421270600) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1130534357481406472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490065) (lf 828759097989267470) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 9371900847131911159852) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 936839992360697894) (lf 1925349) (lf 1925349)) (node (lf 3490125) (lf 7674728330355460833316) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 8265096193911231774748) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 9371810780636921724982) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538450182190) (lf 5460875831733246869512) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3288457225) (lf 918829992434565166) (lf 3288457225) (lf 3288457225)) (node (lf 1387141674136125476) (lf 8265060166213724373022) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 5704933445) (lf 1144026463994495052) (lf 5704933445) (lf 5704933445)) (node (lf 2056427) (lf 1044917586317459468) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 1135017065582231619) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 1144031964371599446) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 127553751842828) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 7674737325460087685134) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 918826693429919772) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 819750794927980590) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 127555161251888) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1098992670099505200) (lf 1204357)) (node (lf 128105521160359) (lf 7084333436405832597532) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 9298077843139431333934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 16846340280) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 95668787241006) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 6420241643651337650206) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 900825483825446976) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723298000) (lf 828759097586614280) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182836931262867980292) (lf 864791194952532022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 864785697729937452) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 9371954912317672259668) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523849793) (lf 7305793435686459179020) (lf 8523849793) (lf 8523849793))) (node (node (lf 10671546511) (lf 117653516173379) (lf 10671546511) (lf 10671546511)) (node (lf 12953559197) (lf 7527091331768779194412) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 127553751859214) (lf 16980353181) (lf 16980353181)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 134154378739792) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 7527091322972686172188) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 139649252352126) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 8264925058224903012382) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1144019866924728384) (lf 61028331806735) (lf 61028331806735)) (node (lf 134706483601589) (lf 1098986070345285640) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832446984211) (lf 954868685058244672) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 1135006073419169844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712777) (lf 138001058430984) (lf 712777) (lf 712777)) (node (lf 3482023) (lf 135255500619788) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 1008923970718318659) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 918828887218683948) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3195205) (lf 7674593222366639472676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 1134996726765027356) (lf 1062977068696698950) (lf 13221666949)) (node (lf 59926672416805) (lf 9371846795140289593372) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1008905279020580916) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 135255769178220) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 1008900885470511148) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 864777995108745246) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1008916274136858696) (lf 15101206733) (lf 15101206733)) (node (lf 140204310192311) (lf 828740406157099020) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237141) (lf 918844286085726280) (lf 1237141) (lf 1237141)) (node (lf 1007679) (lf 1144024267790205000) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 639588121155059724) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 1044931880103051278) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 7084261378811794538524) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592305) (lf 9298167914032467279916) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 1062940781927301158) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 8707800041680603316260) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 9298122869240100470812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053954476615417994) (lf 9298059833138968330294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718439) (lf 828740405888663560) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435924489) (lf 107214061289518) (lf 5435924489) (lf 5435924489)) (node (lf 134702591025331) (lf 963857187447881758) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 9298122895628379537484) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127525053) (lf 1044925282898968588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 1144024269602144328) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 7084333445201925619756) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1071941932861472780) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 8707800029585975410702) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 1008898685977493532) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645)) (node (lf 3178861) (lf 882806693846089776) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 891820490707484740) (lf 1204359)) (node (lf 101716168319113) (lf 7895990175650529263644) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 1008901980485697582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 936856485035114564) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 107215269986368) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 7379472335485979164702) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 9298059838636526469184) (lf 130306960629957) (lf 130306960629957)) (node (lf 130857454665904) (lf 1044931879700398088) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14295408787) (lf 1008906378532118582) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669491) (lf 1008900885806055468) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024097) (lf 7674737324360576057356) (lf 1024097) (lf 1024097))) (node (node (lf 12953313437) (lf 138549404860494) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 900805692213452828) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 11745468587) (lf 7379562406379015110684) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 864790089736650804) (lf 5436416071) (lf 5436416071)) (node (lf 68726792429613) (lf 1062963871671484496) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552966797) (lf 810742501865848876) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 7527082316872943042590) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 9371900858127027437632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134705544077493) (lf 8781541966586139164680) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044238822162438) (lf 963875879145463872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 900825489865244736) (lf 12953526455) (lf 12953526455)) (node (lf 794697) (lf 1130512367248523272) (lf 794697) (lf 794697)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 9298077842039919706156) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1130517866685792292) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 1098975077107892260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 1144021518205829148) (lf 1062977069367787600) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 8265060165114212745244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 9371954894725486215220) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 6493884492663606050824) (lf 15906480301) (lf 15906480301))) (node (node (lf 86871016292486) (lf 1135014320024813612) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280234678) (lf 1044913188270882828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1220745) (lf 109964249645128) (lf 1220745) (lf 1220745)) (node (lf 1548467) (lf 117659019165774) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 747682759690207244) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 936849887092932622) (lf 3473693) (lf 3473693))) (node (node (lf 8412490009117514285188) (lf 7895918118056491204636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 7822230230848925761582) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 101166882185264) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 1062977066414997540) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 86866653634590) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 9372080982320913285148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1044913188002447368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080049508360) (lf 1008913530592428078) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973625493) (lf 7896161313535881281566) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 9372081008709192351820) (lf 134705007206549) (lf 134705007206549)) (node (lf 1139548160517701820) (lf 828759097855049740) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164998020038606860) (lf 963882476215304259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 747682759824424974) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 135255500636174) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707362447522) (lf 6641602571436743295004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 138005219508272) (lf 15906676933) (lf 15906676933)) (node (lf 3211631) (lf 1062950678941237296) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335435) (lf 92369916755996) (lf 1071964475802632260) (lf 1335435)) (node (lf 128105521225897) (lf 7084360458003596869660) (lf 128105521225897) (lf 128105521225897)) (node (lf 118210990497927) (lf 8265096203806836424750) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1062957274601717828) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020005387) (lf 13087604814) (lf 3020005387) (lf 3020005387)) (node (lf 131403384938639) (lf 8264916051025648255006) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 7896125303430559924288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 891813890416492552) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 900825483422752832) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 918829992770109486) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 698136016694919176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 1107994369380106252) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 963886874261880899) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 8265006130714777223212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523604047) (lf 936833944576983060) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 1107982275423109142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 918841536836894748) (lf 1098987173883461700) (lf 9463472261)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9371810779537410097204) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944442740780) (lf 129757942603884) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 918828892453707914) (lf 878307491996762156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751783081) (lf 9371756724247253647390) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465229) (lf 9298167925027583557696) (lf 5436465229) (lf 5436465229)) (node (lf 1103514964915290292) (lf 8707800026287440527368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429708439) (lf 1008911876090257472) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 963875884648546368) (lf 12416622761) (lf 12416622761)) (node (lf 778323) (lf 138004279656456) (lf 778323) (lf 778323)) (node (lf 3358987) (lf 6493992582353198022670) (lf 3358987) (lf 3358987))) (node (node (lf 10773348927599370608674) (lf 1144037459110920259) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 1135001672419491884) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 792724804284579878) (lf 827459) (lf 827459)) (node (lf 3342663) (lf 1062950678135930916) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 878296495940796446) (lf 1108016366055440492) (lf 2617368583)) (node (lf 103915728511141) (lf 1008892084881047580) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044945627757707400) (lf 864791189248278582) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 864786796906020910) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 8265042151815214858270) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 9372081006510169096264) (lf 16309215443) (lf 16309215443)) (node (lf 1040507) (lf 1044916486805815308) (lf 1040507) (lf 1040507))) (node (node (lf 101165137297544) (lf 1008916278633300040) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564851) (lf 963886879764824148) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 7305793436785970806798) (lf 3408159) (lf 3408159))) (node (node (lf 30239724199943) (lf 774711505353801756) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 9371756733043346669614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 891809493645049904) (lf 1990819) (lf 1990819)) (node (lf 3440987) (lf 1098975077242109990) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11342520455) (lf 1008893184392585246) (lf 11342520455) (lf 11342520455)) (node (lf 61026184060967) (lf 819747501761806366) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 7896161326730020814902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960177) (lf 1107963582785634312) (lf 16040960177) (lf 16040960177))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8265105202209998159902) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1135024762163740750) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310388927) (lf 1044931879968833548) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832345229) (lf 1135019267223158860) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 101165472792590) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 828759098391920660) (lf 3506477) (lf 3506477))) (node (node (lf 97318121824421) (lf 7527046286976412385308) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 114361558589520) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 7674728336952530599984) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 8707755012281399296048) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 9297933718055750565916) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 9371846805035894243374) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 138004682702958) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812293645844612) (lf 1144001175226966046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 91277957880799342247591950) (lf 1008898686111711262) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323595) (lf 9371954895824997842998) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906709681) (lf 7674584199774221926408) (lf 15906709681) (lf 15906709681))) (node (node (lf 29139004465171) (lf 1008913530995081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 9372080983420424912926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 8265105231896812109908) (lf 5839052823) (lf 5839052823)) (node (lf 9408965512754617893054) (lf 1062950676525318156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 1144026468625399884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997)) (node (lf 3522863) (lf 127555698065428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 134153707651142) (lf 1089541)) (node (lf 8560081976655523119240) (lf 9297969746852769595420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1035937878814244998) (lf 9298167915131978907694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 138004280164422) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 123158389915744) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 783713201815928862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806795) (lf 963875879145553984) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 7674728314962298044424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 105564055650368) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 864790095776448564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712789) (lf 792718755695558664) (lf 712789) (lf 712789)) (node (lf 3326211) (lf 1062977064804384780) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 1144030862041055299) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 7822320301741961707564) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1130500273559961622) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 1062977065475473430) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 1008895937198424092) (lf 1108015263859441732) (lf 11074117765)) (node (lf 24741897609229) (lf 900805692616146972) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 8265060178308352278580) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 16846340328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154370575) (lf 94563235029036) (lf 3154370575) (lf 3154370575)) (node (lf 12953460909) (lf 9371765731446508404766) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 9298077857433082495048) (lf 6510223433) (lf 6510223433)) (node (lf 135805995245751) (lf 1108015259832909832) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 1144019869408149568) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 954873083440300104) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 134150821576712) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 7231916388498450808846) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 756691609286066204) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1130517866820010022) (lf 1990885) (lf 1990885)) (node (lf 3539277) (lf 7674737337554715590692) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208302727) (lf 864780749256523806) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 9298113862040845713436) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 7527172402059630149686) (lf 15772262603) (lf 15772262603)) (node (lf 13503516619794991923246) (lf 5534662808028219293704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435940873) (lf 918841538044854318) (lf 5435940873) (lf 5435940873)) (node (lf 1387141674136125460) (lf 9298077834343338311710) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 6493992581253686394892) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 1135017070347386952) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 1135030262674980960) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 138004279689228) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 1044943974731137038) (lf 3178789) (lf 3178789))) (node (node (lf 96218610196615) (lf 92369446354972) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 138004279984176) (lf 7315693605) (lf 7315693605)) (node (lf 3162467) (lf 134152767979558) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1107999869354246192) (lf 1335429)) (node (lf 128104447402121) (lf 7379481341585722294300) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 9371864819434403758126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 107214062026798) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 6641602572536254922782) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 7822320312737077985344) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723297968) (lf 7231916385199915925512) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10182981046450943836164) (lf 864791188510081078) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1396149973036711974) (lf 900814494748966956) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 118211661586583) (lf 9372081013107238862932) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040481) (lf 7674728317161321299980) (lf 1040481) (lf 1040481))) (node (node (lf 14966579343) (lf 123156241842254) (lf 14966579343) (lf 14966579343)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1062934733740933134) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 7674593214670058078230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 864776894858919964) (lf 16376463544) (lf 4630585349)) (node (lf 1400875) (lf 819740899323330588) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 9297978767246163886132) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 138005219688518) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 139651064332414) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 9297942726354516951070) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 7896161332227578953792) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 7674737322161552801800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 954868679756505152) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 1144013272673927220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 882790748243132424) (lf 6510256201) (lf 6510256201)) (node (lf 3514795) (lf 1108015260101345292) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 792723704772952100) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 828759099465662500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 1134992876326379548) (lf 135255501094982) (lf 13221798021)) (node (lf 59926672416781) (lf 918820091125661724) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 8265105214304626065460) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 138005219999852) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 1008900880973979692) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 7822284265248361283614) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 1135017065582280776) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 7231763265011608305676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659209) (lf 918844280247222339) (lf 10134659209) (lf 10134659209)) (node (lf 417835) (lf 1008918477992099916) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 1098975075631497230) (lf 3375389) (lf 3375389))) (node (node (lf 125905692565637) (lf 7379409283991684235292) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575921) (lf 9371954890327439704108) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 1071947981182058534) (lf 1990887) (lf 1990887)) (node (lf 3539279) (lf 8781587017975575740452) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 9371909845535072895004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7231763262812585050120) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219405) (lf 954858784151855150) (lf 5436219405) (lf 5436219405)) (node (lf 134702322573477) (lf 1008893184392675358) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 9371909871923351961676) (lf 117112149942421) (lf 117112149942421)) (node (lf 1139548161054703836) (lf 1098968478427414540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020865789331144716) (lf 112155421147203) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 7379481350381815316524) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1098992667817803790) (lf 3162407) (lf 3162407))) (node (node (lf 100617059360903) (lf 1134999475544096796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7527136368864564609070) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1130534360165761072) (lf 15638241477) (lf 15638241477)) (node (lf 3195245) (lf 891813893100847152) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 936856486981271620) (lf 1335431)) (node (lf 128105521160357) (lf 8264925057125391384604) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 1135002771931119662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1130517868833275972) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 109962438402120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 9371846814931498893376) (lf 121509793800333) (lf 121509793800333)) (node (lf 129757943038128) (lf 8707655911099364409352) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 99516339626131) (lf 1008913531129298998) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 1135001675372658732) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 9372081019704308629600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024065) (lf 1044943974596919308) (lf 1024065) (lf 1024065))) (node (node (lf 15100797085) (lf 138546787237955) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 7674638250666331865110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 900827138327379996) (lf 1044943978355015748) (lf 2483200005)) (node (lf 11611234443) (lf 7527136358968959959068) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7896071253637961613364) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 1130534362313244752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 819749701120606252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524526761) (lf 810734799580200990) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644899552838074382) (lf 8265105220901695832128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041812513980628) (lf 1098987169856929800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 963877535526600768) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 918839888374759488) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054145634376) (lf 936833943771676680) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3260681) (lf 7674521152677973508110) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 1135030259721961539) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9371864818334892130348) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 127554355945508) (lf 15101305041) (lf 15101305041)) (node (lf 3211591) (lf 882806693040783396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 107213659291678) (lf 1108015264664748112) (lf 1543577607)) (node (lf 97318390292621) (lf 9298077833243826683932) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747652) (lf 9372080995515052818484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 828739306377019400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 1144008874291871788) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 9371810767442782191646) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 9371909869724328706120) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 8707502790911056789516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1515669) (lf 954873085252239432) (lf 1515669) (lf 1515669)) (node (lf 1548459) (lf 123156577386574) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 792718755963994124) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 127555698016270) (lf 3490077) (lf 3490077))) (node (node (lf 8412526037914533249156) (lf 8264852999531353325596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 7896017207143898185774) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 101166881923120) (lf 1925315) (lf 1925315)) (node (lf 3211609) (lf 1108015261711958052) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7305658333200028598407) (lf 107212987547678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 774711505488019486) (lf 1433647) (lf 1433647)) (node (lf 59929625501773) (lf 9371864823832450269238) (lf 59929625501773) (lf 59929625501773)) (node (lf 1144045712696983726) (lf 8707502788712033533960) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023082331226124) (lf 1135002774548742190) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702591025317) (lf 8265096195010743402526) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1008922871206674510) (lf 134704470204565) (lf 134704470204565)) (node (lf 9335178535360133824700) (lf 7231916387398939181068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663780156267462668) (lf 1008918477656555596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 792718756098211854) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 1108015260235563022) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 6715389547731715719196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 8265006131814288850990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 138001864130628) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 134152768061488) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 107213659275292) (lf 134153573433412) (lf 1597579)) (node (lf 128104984289417) (lf 7379508363183486566428) (lf 128104984289417) (lf 128104984289417)) (node (lf 127007083520135) (lf 9371900848231422787630) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241449) (lf 1130533261996294212) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946263557) (lf 116559508168788) (lf 1946263557) (lf 1946263557)) (node (lf 131404458745999) (lf 9297933719155262193694) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 8265060184905422045248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 936849886690279432) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 900827140743299136) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 95668786544686) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 1130481580922486792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 1044949472155140108) (lf 3195139) (lf 3195139))) (node (node (lf 1843357) (lf 1008922871206674499) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 127553751908372) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 127555698081814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 89620667285532) (lf 1044949475913236548) (lf 10000343173)) (node (lf 15771984011) (lf 8265006121918684200988) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 8265042163909842763828) (lf 4899512329) (lf 4899512329)) (node (lf 16980484331) (lf 138004548878444) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 7084369466302363254814) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 9371954901322555981888) (lf 5436465225) (lf 5436465225)) (node (lf 9298262528114529304756) (lf 1098992667415150600) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 1008911880922333248) (lf 12953526441) (lf 12953526441)) (node (lf 778315) (lf 1062934733338279944) (lf 778315) (lf 778315)) (node (lf 3375377) (lf 7674584203072756809742) (lf 3375377) (lf 3375377))) (node (node (lf 10773348923200854310916) (lf 1144037463741677664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 1144008871808450604) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1130500274633703462) (lf 827427) (lf 827427)) (node (lf 3375437) (lf 134152767963172) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 4764917767) (lf 4764917767)) (node (lf 97318390243469) (lf 1134992876326469660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747592) (lf 7896071254737473241142) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1044912088490803208) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 864786790463569966) (lf 1006739465) (lf 1006739465)) (node (lf 8929043885775664726162) (lf 9371846796239801221150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 963882476215320652) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 1098959682334261260) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 1008916274136809539) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1008922876038611028) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 891797947766325260) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 7674728318260832927758) (lf 3440927) (lf 3440927))) (node (node (lf 10847144907794593103878) (lf 783718704608559132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1130512369932877872) (lf 1597603) (lf 1597603)) (node (lf 3473755) (lf 882806693175001126) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13490004103) (lf 1008913529518686238) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060943) (lf 864783498035593246) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 8265096208204882935862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927441) (lf 6493920521460625080328) (lf 16040927441) (lf 16040927441))) (node (node (lf 1543675923) (lf 864790095440904244) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9298122870339612098590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 1144031961552699470) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148555360443678942) (lf 1098975075497279500) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8117414155484147122316) (lf 1135019264605519939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 138001058480142) (lf 16980386013) (lf 16980386013)) (node (lf 3359023) (lf 8707655917696434176020) (lf 3359023) (lf 3359023))) (node (node (lf 101716168335525) (lf 774704903049543708) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377215173) (lf 900815588220796974) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 138002669437008) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 1044942877501194288) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1098987172541284400) (lf 1106053)) (node (lf 128104984289447) (lf 9371720694350722990108) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 918829986730311726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 16510287899) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 94569275613228) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1134999475678314526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 9372080996614564446262) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906513073) (lf 7305658325498614562824) (lf 15906513073) (lf 15906513073))) (node (node (lf 29139004465157) (lf 1135006073083625524) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 783720904437121068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 9371909876321398472788) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040509) (lf 134152767766540) (lf 1040509) (lf 1040509))) (node (node (lf 10551960982613777399822) (lf 116553870327875) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 9371756731943835041836) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 936826796073680910) (lf 16980353229) (lf 16980353229)) (node (lf 3391797) (lf 1108015260638216212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 135253219278918) (lf 872488965)) (node (lf 8560118005452542083208) (lf 9371756723147742019612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 138549740724348) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 7822203200455068467230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 1008911876090347584) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576213) (lf 1044942874816839688) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957683957892) (lf 105558351306816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 954862088324022324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1130500272620437512) (lf 6510272585) (lf 6510272585)) (node (lf 3350935) (lf 1071984264059142156) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1062934734277804054) (lf 17114587351) (lf 17114587351)) (node (lf 3522881) (lf 135255500701718) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 1008892084880957468) (lf 1044949476047454278) (lf 13221601413)) (node (lf 59926403964965) (lf 8265042150715703230492) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 9371864822732938641460) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1071986464089030764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301854223) (lf 107213927071788) (lf 5301854223) (lf 5301854223)) (node (lf 12953460905) (lf 7379562407478526738462) (lf 12953460905) (lf 12953460905)) (node (lf 123709085556937) (lf 9371864833728054919240) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310323415) (lf 5534662810227242549260) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 1144019866924638272) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 1008916278968844360) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 135250333204488) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 7305703364793423233038) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063557) (lf 6346391615862070296604) (lf 99517145063557) (lf 99517145063557)) (node (lf 9371810785588483047582) (lf 9298122878036193493036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 127554490163238) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 8707755005684329529380) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 864777994370547742) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 9371900838335818137628) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 7896107283534492270646) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 6124958618387998687240) (lf 17114718443) (lf 17114718443))) (node (node (lf 5436219407) (lf 95668451000366) (lf 5436219407) (lf 5436219407)) (node (lf 11363464594523139899412) (lf 9371864810638310735902) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5704818709) (lf 9371900864724097204300) (lf 5704818709) (lf 5704818709)) (node (lf 14020088513050138345532) (lf 7305649320498383061004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 1144024267454660680) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 1144037461929738336) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1062934733606715404) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 1107994369514323982) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 954855490448949276) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 9297978763947629002798) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1062946279485440048) (lf 6778560549) (lf 6778560549)) (node (lf 3195235) (lf 7305793449980110340134) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1108015262517264432) (lf 1597573)) (node (lf 101716705222821) (lf 7527055294175667142684) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 954858784151945262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 891820486613844036) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 98967322124340) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 6715389548831227346974) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 7896107289032050409536) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469257216176) (lf 7305703361494888349704) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10182981059645083369476) (lf 900827140072210486) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1396149973036711958) (lf 918828893258481708) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 135804116164759) (lf 9298167937122211463254) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040449) (lf 1044942875085275148) (lf 1040449) (lf 1040449))) (node (node (lf 8191210140077751713934) (lf 123151745400899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1071941932995690510) (lf 6510338135) (lf 6510338135)) (node (lf 3408183) (lf 1044926383081701398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 878307490923020316) (lf 16510681272) (lf 1409392645)) (node (lf 3154485291) (lf 8264961085922410414108) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 7379562419573154644020) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 127557308735568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 783720904101576748) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 9371729702649489375262) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 8265096213702441074752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 1044943974328483848) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256632915856606773254) (lf 954870336271843392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 864791195288076342) (lf 12416639157) (lf 12416639157)) (node (lf 794709) (lf 1130511267736879112) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 6493920524759159963662) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1135024764781297750) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 7896125292435443646508) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 882795697320525860) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 7305703376888051138596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 1144003926019784732) (lf 1108015263993659462) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9371909858729212428340) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484301) (lf 16846340340) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911367) (lf 1008913530458210348) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 7896071241543333707806) (lf 3691405331) (lf 3691405331)) (node (lf 123159329734856) (lf 1144024264971239496) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144050111280365782) (lf 7305550241306580729868) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1237129) (lf 918844288233209928) (lf 1237129) (lf 1237129)) (node (lf 94905178124558540946620442) (lf 1135019267558703180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 698140415009931276) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 1107982274886238222) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 7526983236581629083676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702576) (lf 9372080991117006307372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 138005085208614) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 1098992669294198820) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 918821190502998046) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 9298167905236374257692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 918834384776822838) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 7305550239107557474312) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219401) (lf 1008901984982138926) (lf 5436219401) (lf 5436219401)) (node (lf 103916265447589) (lf 1134993975838097438) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 9298167931624653324364) (lf 134705007206597) (lf 134705007206597)) (node (lf 1139548161054703804) (lf 6494001588452941152268) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164980977407000588) (lf 112163272900684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 7527055302971760164908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1130485979371716622) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 1107999867072544782) (lf 3211559) (lf 3211559))) (node (node (lf 127005875364007) (lf 1144006674798854172) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 864786791201767470) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 134152230141979) (lf 15638241445) (lf 15638241445)) (node (lf 3244397) (lf 936849889374634032) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597575) (lf 734173611149213724) (lf 127556503666756) (lf 1597575)) (node (lf 128104447385737) (lf 9297942725255005323292) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 1144009971320078382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 127556503429188) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 109964250382408) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 918839882334961728) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 1098975075228844040) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 1135007172595253302) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 1144008874627416108) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 698134917183275016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389402689) (lf 8707754992490189996044) (lf 8389402689) (lf 8389402689))) (node (node (lf 1581215) (lf 138551552344142) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 792718756500865044) (lf 6376054863) (lf 6376054863)) (node (lf 3473723) (lf 1044931880639922198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 918823944650850332) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 15772000427) (lf 864776895597117468) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 8265006135112823734324) (lf 4899528713) (lf 4899528713)) (node (lf 13429788191944845590572) (lf 138005085552720) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918820095354028164) (lf 864785697394393132) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751783085) (lf 8264952079822667284510) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9298122889031309770816) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 1107994369111670792) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642899) (lf 1008911876090232867) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703145) (lf 105564391194688) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 1130517864806744072) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 1044917586451677198) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 963864884029276204) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1062939682415673380) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 774708756708950046) (lf 135255769809004) (lf 2617319431)) (node (lf 95119232770189) (lf 9371864809538799108124) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 7379562420672666271798) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 7231754255613330292744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115988618) (lf 1144008871808360492) (lf 95668115988618) (lf 95668115988618)) (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 9298167929425630068808) (lf 16309199059) (lf 16309199059)) (node (lf 1144050110474928310) (lf 1098956383799328780) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12416360585) (lf 963880282359513160) (lf 12416360585) (lf 12416360585)) (node (lf 1548443) (lf 138549740404814) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130500272888872972) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 134152767782926) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 9297870667660967264284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 8264952088618760306734) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 138001058758704) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 828759099599880230) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 954849988058832926) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 783718704742776862) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 963870381587415094) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960233) (lf 8781289765007005958152) (lf 16040960233) (lf 16040960233))) (node (node (lf 1225023082331226120) (lf 1135002771931029550) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702591025301) (lf 9298113863140357341214) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 1144030862041055310) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 7305703363693911605260) (lf 2089087) (lf 2089087))) (node (node (lf 10537312397) (lf 1008918473160097859) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 9297942734051098345516) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 792711607997562894) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 6493992585651732906004) (lf 3391789) (lf 3391789))) (node (node (lf 8486322021408760414342) (lf 7084324429206577840156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 108864000450630) (lf 16443547845) (lf 16443547845)) (node (lf 3309935) (lf 135252279689264) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335443) (lf 774708756574732316) (lf 135253085061188) (lf 1335443)) (node (lf 128105521160329) (lf 7527082315773431414812) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 8265105211006091182126) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638012073) (lf 1071964473856475204) (lf 15638012073) (lf 15638012073))) (node (node (lf 3020136461) (lf 123156577386531) (lf 3020136461) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 9371720695450234617886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 9298077853035035983936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 127555697967112) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 918839888039215168) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 954858789789138990) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 698139315229851656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 8707800028486463782924) (lf 3219847) (lf 3219847))) (node (node (lf 15101075613) (lf 1008922877850550356) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 9371810775139363586092) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1062934734143586324) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 135252279476246) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 85767142006812) (lf 8707800059272789360708) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 9298023790048298139676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 9371846808334429126708) (lf 5436416009) (lf 5436416009)) (node (lf 15906726093) (lf 130857454231662) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828892453707908) (lf 918828892922937388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460911) (lf 7527091324072197799966) (lf 12953460911) (lf 12953460911)) (node (lf 6510223439) (lf 9372081002112122585152) (lf 6510223439) (lf 6510223439)) (node (lf 1135041811574325428) (lf 1107999866669891592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 864792845495992488) (lf 1135012670488936512) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007711) (lf 1130533257969762312) (lf 1007711) (lf 1007711)) (node (lf 3408145) (lf 1098968478561632270) (lf 3408145) (lf 3408145))) (node (node (lf 10773348927598900822020) (lf 1144052854756982908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 7896161321232462676012) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 138001058676774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 135252279590948) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 783713201077731358) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 1144000075715428380) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249731208) (lf 8265006136212335362102) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076637231) (lf 8707493781512778776584) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3288457229) (lf 878307492130979886) (lf 3288457229) (lf 3288457229)) (node (lf 1482805) (lf 918821190637289502) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1008918473160114252) (lf 16309182611) (lf 16309182611)) (node (lf 2089211) (lf 6493929530858903093260) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 1008916280780783688) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 1008923975550238806) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130512367516958732) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 1044942875219492878) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912192639614982) (lf 864783497901375516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 7379517380278345973806) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 936845489918836784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539291) (lf 891813892429758502) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342520453) (lf 1134996726899245086) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810471) (lf 92369580572702) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 9371900852629469298742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927409) (lf 7674512142180183867400) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1135030259721961550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678910) (lf 1107982274752020492) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 810742496161595436) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 882790748645785614) (lf 15101304989) (lf 15101304989)) (node (lf 3408175) (lf 1098975076034150420) (lf 3408175) (lf 3408175))) (node (node (lf 92919941079177) (lf 7822194192156302082076) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 7896107279136445759534) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 15570763931) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 1098986073029640240) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p33773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc39c873710061e6c3f0867f0fce1eec3b88fcd22ee188c34b85bea2f309e40ee517787be06a430081df082e0c2428186d4a2eb09d406d51738c463f328b8c2911fc545be025815a8edb06a43b6516d8fc21dc28b5c551093145a624b80b8a2cf174c33a516584f607728b1c61f08b914767d880e3223e3cf228dc51b0a9e1472806c0732019458626a8518a2bf1a642fb85dea0d70f94835515d82ee44928adc02b004e3ba28a8c3df082e04c48a887b686571f8439b432986520d6c1955159807644ca8abc5eb0c41455635a82d70d71454e0d4911383ba444c03c442187ce10828a8c7f50e950c1e036842486070c1c1a98302a14701cc851514f827616a428c514d8236161427d514b86f20dcc1ba8b84a29306bc02281ce8d7f031c0648a768d731afc2e286b88e070d641a88702a28f131c2bd84a2901320243bcc7fb0ef11db63b687b303ba032488c5145845e0a1a8a1c5fb03ad4506190831b044513b62768560a27f022c05a513d8d321ada18ac6990bee1ada189c31506260dba89dc3e50bf6075c08a8125004602a4207513987760c8a89bc5db004506f60d38031049e06f289ac08b01a144ce04580b88daf1a6435d46d38da6173436b5131836244be30981f89f3b0ed47ce512d81aa08d40458270a2570f942bc857b081d1e463ff8790a25309ac1398235016d449e36886cf0642145a892c08b016d448e0b48163016d448626b86a4a23f022c069511d836608d4011511b802a177a88cc601082b0f7c20a511787be017c20b51158362183c2ef51138fca1cc2888c3570ac1443e4018732a21b1ecc40087309fc3004c7f0510b84660a7a3e7c7ff0f9d44262ef86e10d3e1582883c3dd07e11c9e39387b0a20b069c0de51038dc21a6c2b051018466024406850ff8d621bc287ec4630ace11f287dc13b0b52063a05fc5ab078a1c0a05dc0bb001202fa87cc4c301e943de2c083f7093543be36f85a70d961c02876c6ff06320a9a86cc15f075a032c0c34fa38d5a1a9c2ef4fa18b463e5a7cec233056e0a927cbc6df07721c0a379c5870de53e5636e86f10de61a642f885de9f270afc3464f8f835e00fc2fc82f5042607527c6c04b08113e2e00c80130b52034a38fc0050e3e1c72289c62b08d510a603883e70a2618442144f3387861c12101c5ed080d03660d88317041607da029c0d900aa080c02c805100ae3e2c0748f9300a63ccc1478fe31f413cde1df86fe8407036407480eb00aa015c029805104063e547c690d91fc63e8a101c0570406036402a80511f1d080e30a81b101b201540288f971e6e3f8c0fa82031f393cde7cb80d900aa014c14786891e6d3e5e06c80e900aa014486e8f969fbf0e640d144ef89d613bc2b04fd98b5a068a06ccfd900ae01647ef8fd901b243ba7f1c1b10c12081c0fa40d980a2062c06c8fd901d2016487640d9851e036214ac091052a03427f0c01901a53f667ec80eb00ae05447f18fe0a1eb0b6c1b750db8b02127a7f1c1511fb2015c02890dd1fc53f667ec861521e93f667ec90db0c2a06c4075805300a21ff40fb828f04063d4a7ecd0db01d203ac7ec50f587ce01440a08428a1b718541f380510852436c30a805121ea05043fe50f5828206c402882bd03ed1c1636f8704a1b7014486e80e921b543ce1f281af009a008a7efc1511fbd43c626a8560a1df016402981511ea143b60a88feca1d7110c14650e98be6124c207474590061d126c8cd911b1e1582873c44121ad43962fd804d0815438e3f087ae9f1f43747c7476790061d9a870c18b01ad437e34c86d4a1bb111c146c60721ad02560b4809485170a34145836ea1b705447f8442387ce108a86ccf35051e3e3285ed0bd21af0f9c21250bd8c1a1854150500d87ce42f27ecc05500ae016402890011f2a3f641f386150852144c80650d5857e432a869c1c3004543462bb856b1795433e2ca859d177143363898bcea1970ed41ed50c9895e431e395875ea18b1c4c53950c38b4e430636f8702a17f1b7c0fc860f0c261c1285ec615084942ee30981f6a17306c40fc50b787120b0485841138226047c01150b584660a92859c58109f142c619e83daa15f0f9c21450ad87ce185421447fd836218540fc47c790221f1a3a3c7f50e8d1fbe3fe87eea1571a6435a478b8c9e194c5e5472f8e5e1e2a854c57d0726429e36e86f2a14b200c3d550a38c2a07da3e5c7ef0ffa1eb2395c72b0f951dde40387768e531ca43e950a185760f6a84fc7af0fc21daa84ec3892119426e3c487ff0ea11bfe36f86fea13305940b480d2a12f08cc15050958b821b42849c60b0da142461b182a8a11f06cc0da836ea11b08cc137508b88ce1582844c3550541421e36e83970cb21bd2842c061010a00240695083873e41b2840c0c120ff1cac3a080f4a0fb1e7c3a7c8070e9d1d0e3d280f50e5b1cb43a1507b83820e3c1344787900e1e1a83cc3e907d6158283bc3830aee418283ac2e920e141ce169907184660e3c1b7506f82ba15dc0b84bdf87420e7c5ef506d859a0c3a835c5f708191f96400876c81af035c00880d88f4f1cbc3d347858e5e1e1238dc71b0fca16fa3c0c7fb0f011df6408877ca0d3135427d4805900e2012833c79d0eb320443ac47618fc61d82407c811101d41961c7826aa0c71cb43aa506182ba027c0b9905f81ea41763a788070e7d) (ReplayFast.packedGroup 6 0x1c020fac1b103e907ce0d881f288d70fa4235417d82c605f20ebc1af03ad07560d781d483a306bc0e841d3835e074a204c3e50811103e1f2840e8c5f1b8c31746f18dba1bc2377c6dd0ddd1bb636e86ec884f0f9c21342dd836a0b720e7c1af039d063e0b2818e8deb1b7437a440b87ca102a203c3e5080d0c860378320851f01ac1474db3877e43ba05fc6df017d1ff603987fc90070f9487248018b0e421a3fcc48f081509ce26a851484db09b41aa82728fef111486b47f580ce435a3f9c0670fdb183486b40d98be603623edc3bb20e51d563aa834f0fc61e623b9c79b0ee50c860d8832121751f4e0d883190c2607ca27ec1b109f91ece01680788f5f05fc0d14793a0fa0f3a278c3df0f2503fe07f856089db13c427643f387ba0fca0efc1a903bd1eae03781b1064244ba3c9c505082d1db60d491648e97150c3e987ff0fb51c9e03690ae89fb184c8c7442580e642b2000cfc909fa181c1f3800108561c9c2128e848e6b14443fc472789fa00047e4872723261cd2393cfc91f72086c7d884fd0e4e01b40718f3c8e93160427d442580ce109239bd14d03451cd621e8fc28e4f13f4000842b051a3f2227ec4fd1f8a10dc000471d90061fb2332c24d0bc611e4331451d90221e4c1a741e18e961fd439a40019f92000428e8fb900da3cf40338e8500e63eac303805101c63ec410d91931f863f441ee86851f96178c8c387af0f56200c3f0876f0fe61fa40f0451d9f72056428e410f81fa139c01b810e8a3b3f2428e80008b7b06a48bc45bb8d321b3a28ecfb902a214747d58fb900a23e247428fc50c020f7c28284170f66200439887488b7300a403c451d9f720144037806b1e7a3e247428fc50a0a038c7d8867f0d0a05547e68fcb1ef217f4256851d0c4603f43dc91510fc20314332451d8bfa12b420a450187260bf2000c00109fb3a140ac8fb8881b0f9c303844b08490c760d890a283f313f42a3850082670f94206412b8aae154428a40fb80760212043c451232100067e48fb9010e000439385bd0b7203ec7d5805700f21cdc3f0877103ba46247e585e321d503ee0d8820b21460c647e840d987ca011c09940879f8a03647dc831d00b200042de85bb0b7201e439987390e6e1cc4401879b0fc2200438e87bb0ee2105c07d8fab0eda077c0ee8f3d04ea07e4043800502561fda07dd1711fc503667e28059000217842dc80771f62038c0748f3d1dd2022c7dc851d1f5606c4304820b01b203ec310451d81d23ba40718f3d011601642dc81f90e9103ee22b8f8907ca011c282851d004605fc07d91508fef43847c446638c4618e20f0c1a90cfe3f342ff82810c461fdc0f0866306121bdc3684db18d420dba000c0011fa11c9e30383e71f9d0a3e1478fe28517173c2e8802283f306a439b87e10ee207e2001d16d0f7100060008685000504be02b8078800700047d880e91dd20a2c0978fc500063eac39380570f6e3f0c8c387e78f56200c39980788f6f0f9c2f48047088604ce24b840a800704bc7e28001051603a477480e31e7a36cc6d8800302663f0a0fbc05500f104be000828b025e07da145c0e91dd200b40148fc31ef2125c8ae41f785163eaa097c1b100b210440748ee901c63cf400085e90c0a01dc6d98db100f21ccc39c88030f361eac3dd812f231a3f0c0fb9163233500060008fab0f6e3f143f383e70c0a36cc6d88025005a456c7e185ed0886109c205850b0a22125624a84890ac11f9e02b87e71f713f3e01691808ff3142c2b047e7a31601e2393cfb11f56015c03b8221232601e47e187390e4e04ba3dbc0011f56015c7e5828b1f6245dc02b8fb90e93055403c80291ef10a2e07180e91e7a3ba41458fb887e309d48a9428b85160c7601491848517180402b81a922e609d488941f983ba09d406a40018c0a36cc6d881b100023f140fc81f503ee464c18e83211f863e241ee802d00aa01e439988030f5645fc1f9812f1f9e13847d885eb0d321ad41c9828a83f336cc6d882071f62038c0748f3d1dd2000c7e1802d026704bc3d588030e6601e402a84291f1104be01683dd01d23ba41f883f308da139c8ae8f78800717b4221919a800306c47e5860507be01640fc81f503ee0c241908f89000601e4000850502661d2c3fa87b722e2105c7d885fd01c63f3414d8f3c800709d402c83df0c0a1ccc39c873110061e6c40087e70f761fe43a491711f62038c0748f3d1dd20a6c7e686230bfa198c20b86f70a06447c367817f0d2e04bc00185bea2e345c48be8fcd0bfa10528aec04301c6457479e41f9840e3ec407180e91e7a07e4774519d82ee010c05b519b811606c41f28047081610340118495091213648ce41f9840e06c430286910536466c0fc519d8ac20634069519b8116078c06a51998d3a0dba8cbc31d063e0dba8cac1b103ed43ae8758fc2a327181c22191918bda18828b9c08b01a909560218177011a095405a47f78d2e16fc33f91728ccb1fdc332518f863207da8c4c6770d0a46247e6518d9fa20f7c1908f890a0a105c2fe86771f99462e39988030f560a342218fc3230e3f428c4c27b1f61461e1ee802d07e6139c8bf8fcf05ee3de28c2c1551ef1460e3a7875aa3033f0c2218424a21f443c3d5517f805a0fcc2708fcf0bd61b5a8bed171051e3f342568f3ca2f706a430081dea2ef181430081a907be)) (q (ReplayFast.packedGroup 6 0x7641864189875216640968189061e477e3c8875ca3bb15f48e351db8bee102a8ecc60f03e5475e33783c30542475603582a4a3a7136408051d184d217d40ea51cf82320c028e6c1c105fd472e26a8516a39301ac01151c78ca2429a863d0c7096147163088420a3870d8c13551c189aa13da8dfc35d04d546f68dd847c82eb04240ba47858f0a1f328ddc7c10ea546e630887f4a36f17e40e851b588d615828d9c4fb09ee46c60258fc2a35f1ae42fc81d70d6e012434d84f8839f01240e751ad83c60a7a8d5c72b095d46a62f781d0a1f3028c06282af030e43e48d3c7410ebd443602b84370c0201e488684168063179c01851a58bde00fc0e951a38c020772278c06b09e146863b5832b20af014c03c473b850e1e0439d4ec5878a16ac38044a38b461c02147c06d0fd9000e2818309000506e682b81b909463b1433e867f051d45c60388518a1c300a421e917ca0b701140e94e4d8bf6393282ac36f0d3a0b72827c5fb009a45c2822c1f50fb6465218bc06f062e4652807c0490bf20bec0ea4fd5808e10227c3c5fb009a103a7bac08f0a253cb62e985c30d7539360268132837306e482b47e788821f5a147d05501de403a0dcc4a31d8a06e480780ef20aa03a4796919f208a00b47ba82ef209e0a3c726804500863f547c385e722fa128c762802d051e01643f34e4d89463b140dc900f01de41540748f2d233e41140168f7505de413c14780591c9a01e27f4c5e7220e44142368241226539362518ec50372403c077905501d23cb48cf9045005a3dd4177904f051e0164045905b1c9a392c3998731214a1d9c3f2876d1fd201ac8b98fd50bce43828cfc5ed089a1f5a7e7c04b1f9d1f5e02387d6a3371f043cc5173840245ca8c6c5ed23351db62ff876c9eeb06e480784a31d8a038c7ba42f385e607528bdc071051945462f3910685df181c8a841b983723cb42518ec50d120bba818c12106010fc6232862e87b30b4c19342ef81d641520dcc68903710a3e2518ec522f610c40239044837306e410d9030837306e4818418b831601a488f425b84ea20420efc06d051906e61ec905509463b140dc828f1fd106e62518ec520aa0bbc12d825d1faa00ac120905b00ae17fc03c84a31d8a015c01587330e621d9c3f281b903be0b7c184833e84b7096c1f884a31d8a009401581d31fa9096e177825b0bd6186c3778b330e2a2d2212dc4a31d8a467c12d8fd500560fc61f8918d1fd10fc682d84a31d8a015c2ff83f10591467e2518ec5004a011c0228043208a3f547c385e723423fa402b919f00f146862518ec5051f0a3c0728f74a33f1ccc852917ca2a3111c18342ef89463b1421f915084b7096c17781cea337110c205518f8c2a07d28bdc4a31d8a10ac21a843122f546361478f7509463b1434480e520a900c601882492209462e2fc81d4a313151428c5187871e42328c2c12120d1460609b8100a2ff17bc0e9517d89ce0fca8bdd055208a17b43eb51798a0a10cc20b51778bce441484f83f2a2e718242f79171a32a07d40ea87db03a545b62fd81d4a2cb0d74137515f8082113c042515d8bf6074a8adc25d03a51036033840ca2a70f6416451518d124152002c03707ba03f4002810ea287019c2258084a1c34414883824121c1128e0ac9030893b12742a484a2a277180402f827b094e2042897c6530d1d13c614d860f2171017602e84f0a24f1d5c0b950fd8c5243f2890c61303e9446616d8f8ca22708ec2ef50ff89ea103a316c62d21fb023411f47e98c020f7c02d81a901fa00dc38f80c30fd143ee2d285b6a1df0efc1b750ed8afa1bb2875c60d215d43a63cb874ca1cb15e427c50e188da02e208bc117020143661ed83530645000e0ef8003082d42fe1a8832ca17717b420550ad8c0a1882851cc11025a2f8a843c54f0b6d41ce30285baa0c30b640804fe389f2155c24d4747840a01943a34fd18ec6150a7e7c4f520d53f3603384229f9716ac0c74fc98b4616da7e2c46701293e263918770902320447c44fc38be6102a7dcc54f09f520463dd88078ee607723a3c2910c1e07d2002c74700091ffe30a84268ff7181c21347f98c26449a3f4c05d22a11f8e02b91528fc306bc89d47df877e43b23eec38120c11f660d890be8faf0f943fc47c387ca457a3d4c6dd21fd1b9e25c90fc82e305740b8418182be06020c3c15f030d06ee36c86e6834f069c0dd41b9834e06e20dfc1a7037d05ce0ae817282eb05740ba416d82ba05b20b7c15d02dd0fd61ee83f48313057c0c4418582be06120c1c15f0305105e1ef841683bb06a40ee46f98db61be23b1c7a90ec51d5e3d487568f371f8c3e147258f361c9239cc79b0e711c8e3f087228f731f843dc47c18ff61f023a0c7fb0e811e263ff87888f2b201c3ca4721900e1c823dfc8070f7d1e5e408879681132044044478d90221e322dfc7e90b7d150e3ef85428f331f742a147978fae150a3cac7d90a850d3e3cc834e8e771e5c1a747218f2a0d3a044c73b0111001639080048e471c8c00247258e4a00127d8c05f22f50c1e1f383069f5706bc8a14f8d8dc244820dec5e503793e2602f91188e07168c3814f7982ca43ea289c3e90a251bce36e86f29e7b167486c4ee987ca3e32742c3e521d1080e1f28202852b01ac14a410182ce0402352c6e10d4908fe0d9823e8dfb1b7c37e47018dbe) (q (ReplayFast.packedGroup 6 0x35fa41dc04102d205946d7847916de09f40688d708fe337342af854d1ad61fc442d8d410082128441d8e1e90b703a46b5483b88f22c3a3f8cd6b01d201fc6a040db8c7600fc06d8d6b01d2350206dc54d0abe05a40b390f3094218ec01f835706d209bc3f8924902d20594126883b08f22dbc42d80db1b21216e5b7855506be07d43098705176a19845d547f1809200fc0b4816721e600940e392490fe220ee0748d2c8fe309340b184790bc619945b789fb16fa1fc413d90e307ea04246ca82011b3918ee1ab836904de157c0b3835f0a9a05a431d88c1035e06dc87988c71076008c25083e710b6234c126924d1ad6356c6ae8d53054209ec6b182170c3e345c21888e091a715342af84a106d2058c1af8d671c8e49541508dcb04f62394052882490b70d5c1b4826f118205a40b381af004615342af90f30942058c92e8821249e0d5c1b4826f0a9a157c0b48167118243cc25081af004620ec0db863b06be4934150885a918318ec1ab836904de059c2aa835f0a9a05a446088f91b9a492c15081b10046430485388d90e0e234a927c0a11acd492e6e6816902ca22c442d8e4704fa03446c6485b916205a40b280db02ce05a46c881b100460f9442d517584fa036c6a44dcd9b9a492c6b348f9918218ec1ab836904de157c0b3835f0a9a05a425083e5004606c41508dab1b2222c46e688f91acd3736124824d1b6d36466c8827d04f237326c8c55f0aaa15342ad8d7304f636426d5c16902ca036a460c63b06ae0da4137855f02ce0d7c2a6816902ca379c6aa8deb1b5a230412784a107ca008c0d882a11b7622c414080db1ae918ee1ab836904de157c0b3854d02d2059431d8de71aaa20ec6d6824f118212841f280230362174442b8dbb110e49640de8ddb0eca180402f87e503ba09d406d88c3019635d2460cdad049e059c0b4925d08ee11e46ef8dd907ca008c0d885c91b56102a41dcd551bce0d5c1b4826f0abe059c0b1854d02d206bc87980230942376423c88c1013e20ea47ccd531a92354413c824b1161231e0b38169118d18ee8ba835706d209bc927816702d218ec125824d1aa206bc011824d02d2059c1258d5121e615342af84a11aa60da41af9099053e352447c82790c6a239247ccd5306d20d5c1af854d053e352413c90a711f1231e0e981af0b8e008a31dc35706d209bc92791750c7615342af84a12132231a92ec16702d222fc4608022a4b7496c23b84711ab5496e6b084791c25231e1b4816706be05a40b2829f1162216c01188c310ae496c45f485b82ca231c460885b24b7032c6bf84791a9118ee1ab836904de493c2af816702c615340b483e521e6008c461881f0c7636ac24f88bf097602846b04dab889a113c11288868c770d5c1b4826f02d2059c1f280230b9245d4927855f06be1534205849f1b5618ec6a9909907f6496c6a44dab82d2059c8798dab213205a40b383e5004643cc1af83fb1ae2496e13c88b08c7705a40b383e500461724205846d0bca06f43b487ef099618ec929c713119545d61ab836904de493c2af81670a9a05a46b39175004606bc2e48db70492221c9298e1b24b6102c24f867d1c75496e0d78d6706ae0da4137855f0a9a496c45f849f089a113c112525b82c6028440f5259a1ae495e22284430449494e1ab836904de06bc6db8d670492058c40f855f0a9a0fb42509251814222fa8bac35706d209bc9278dcb1ace05a40b283e507ce386c71380330c02017c9288db70492179c88291750ec949462e381d31c76085c92951758fca16f40ee91751b19493e2af81670a9a05a40d8802307ca171c250924f1ace49446db81d324ab07fc929c0e91a7949460b1824924a1493e2a6855f07ca1284926824b1182493c6b1854d0abe0f94250824b1182493c6ad84710cfa3582927c1630496493a926c5c702c6493412692519182493e0508820a49b35440e982011ac522c60b38169116222bc011524b84963542924c03f1a2e491e0b4816501c6034c6a447a98b060e4c3d4504f8c2a01cc8275245814a05ca921c1e3066a08a2920c63f0c96177a8ddc4b90ace02940b991bb246d48fe2f985f109ed1e863c887a0a47b1b8c91dc62b0ac10fee0d981b1053d051626483fb08bd050e0a18145004548e626a84f8a46f159c23f52358c9218f42ef52338d521abc2ef52318b9a170435d522f88be115c30390aea45b193c250522b8ad64892914c0af02f9489e2ab85510a31488e15e9222a44b0e0404f8172885b10b421d8e9aa447078c15152218c4e11aa90fc3990de147b62c591eca43b0464181521986ea0ab490c521b8bf2075a0f2c1e504410a9e19a81e904410a8e153835d054548661178252a42f193c24c521583c60ca2909c66f241d47ee36591faa423046c27c520f87864302906c661050d482e3e0875ea4130b340c452078afa429a902c70d0e26336a901c5f903a5480626e8100a3ff0e3485351fd8a8e14628fdc141064d47e62d38f96a3ef17d40e94785850e1e1425851f58f060a1a0e8c5f503a11e0e3b08782a3e7078c15042e3859a0b8a8f8c5f90bea1bd28f7c6350ae606ea8f6c399214d090e1a6824305c511fe231847e8e4707b489c45bf8e4616fa8f5c64d0c82177a8eec39723b947a60e082fca3cf154424f47d18be604ca397c2e50e5e1f428f2c557093d478e2be86f0a3c3) (ReplayFast.packedGroup 6 0xd5c68b428b852623946b38047121e1114033828b21ad243e69e825b121d23fe0b38169036201cc0114293896e15342af849904b636344728d67224600ec47f425b9a5242640358dcb1a3e379c0b2825b0526035a12dce270c02017c84c80611a7a10d40b28e47094e096c06b4d2991ca359c25b8d1f1bce25540b4816500da0ae40684d1f91f223946b384b706d20d5c1558d1784d625562af81630a9a05a405d80b5008e126247cc8e51ace12dc2af81670a9a05a402288f911ca359c4aa8d8d1a2e039c6f34d17808a058c0b48d1692ab23946b3804502c605a44aa8de71a2f097405a495580c203bc69e490f81ca363247fc0e51a7923e687984992245239647280eb1a79239607088e51b1923ae2cf818691cb018484c48b1967a1c3c5b3485b8aaa0d7c860483b9bbe129c6ed410d821a1a1c017482180e6463a3e8c79f079d1c7e3bc87a2882f105c38f80dd01c234d238fcd1701ca358220bcd1b1a9203ac6c2410d82c615542a681650b6e068a04dc33907b500be410883b005e037c0718d16805f20ec018802f1a2e3524036806b00d235746a98d4f1ab209f401481551a9900be41d882101d2346c41080e9107600c40368d3100d6348c30081a907be01a46908051000e0da41ab81630aaa156c282851710b6055468f80fd005e22c43b787710e8a1c7c3dc80990136105c0868a01085610bc270826f0fa234b2458c16503ba09d406b485b904203a4694883b904200c403081591ab2037c6bd4821806235544108d7501ba216c692483595520324575482180c201b403580691a4a376c6dd8da30c77009c13ec505221900c66a88031010609f2018c04f1aa2366439c827d06ae0da4018826903860a2c0e281af1182208432385df07ce084c10b81ff0382058c2aa835f06ca156c0b2814f02a642cc41d83230a2e255441a886b11fe243c47c8109025a364a018c04f1aa2366439c827d02ce05a401881af007e07fc10b821300460f9c0b1855506be0d942ad8165029e20ec1918517117a20d4435890f11f2027c0968d4e80633654410846d009e35446cc87390c76037c4588d6d1ad600e42f38d9d006122c66ca863b01be013c6a88d990e7242646bf842f1b1643746c048219aa209f403f88209077385c2178e22904b17240114821809e36643418d9502d2059c41d8023009e35446cc827d0c7623ac33c882503fe20841248db49043058c41080a124b920961b4816306be0a846d58d91104a22c405288e491d705a40b3883b0046013c6a88d9904fa18ec1b4835704d207fc33c83e71c46371c1b4835f054238fc6d5827b1b1612b44754d95809e36643418d629077013c6cc863b06d20d5c0b1835f035e06c413486790d060a846d58d911162208c47180a51ac51ce62f98041089e20ea13ec27d1b2a366213ec7391ac618ec6f590990e7238fc31d836906be0a946c5827d0e7238fc6b18d510c760da41ab8dab231e07d46c58e23051612b401f82691b6a09245b84deb86d20d7c1508dab01be362a39cc7391b31367684f91069b33366431d90991b3a039c6a44d9d9bd636626cbc36906be365a6cccd610c76037c84c8d849aa318ec6cc8d9d1aa234d26cecd9d1c19387e19d82209c1b345c6f5c0ed0c7536e633b8db89ba710f421f8e129b9b33c43878c9c9b5f05040ad4d9d8c7635446ccc63b0e72358c0748d389b2f0a846d54d958cf2013a6b8c43d086e38326b6d0991ae135ae84c8d7e9ab7174c32d4d5181de03a46b049598c4a44524abc3e507ce116a47cc16702d2255c4ac80228c7718ec6f148d39bb2377c463c5f3107523060b381690bb244da41dc48d08151dae443809f10350a2e0b38169051518ee027868310b618ea39cc683009d18ee6ef8d25037b03ac6aa40db8cee37aa027c63b01b6379c6aa804f1bb2010469281bd085610dc3b541bd808234940268dad004a46840de404f81b635546f3863b004a178c027824f1b5a00fc0248d251b2e10f487087b10e72415a3b5c8c11bc5013e2a6855f07da128406d8d551bce11e431d835706d209bc02780491b2e0fb441d404f8a9a157c1f684a101b635546f3863b004a0d5c1b4826f10b6013c0aa8d251b5a11e42f181bd161e1dac11590e3220e10ac21888c1851a376a42dc1591ba51fc64fc80a11741036e06d8d6701be42646c640db8c760d5c1b4826f0abe15342ad80db0fe2216c4638041007e00f425084f911a623e446084531c2d23e61268479175a354406f90991ad9234e2ad854d008200f427c855f094200fc42d824d11f211e45d68d5111a61fb46cc4d5182c627ec1ab836502122df40ac82fc91f30104460867d1c2d234e2af854d07da10bc2508ba0918f18ec06d87f106ae0da4137885b2132037c68d48c181da384a42dc55f0a9a345c020803f007a12846e68d630cfa496c6a68d5b107715342ad84f909ce2eb23f8c0e9248d1da606982a481b70da41af80db21320a9206dc0db0ed205a40b280df0fe2034468d47f181d2036e3b4835706d209bc31d80db0fe237340128d511a2e179488287650fca20ec42d8d5300ae1db242dcd630416356241dc35706d209bc0b4816522ea2c1a3b4c35706d209bc31d80db0fe237343b48dab1a9209f403f8b068ed315342af863b008212841ab836904de036c3f88dcd02d2059441d81bd0ed21fbc33280df01a2)))) (q (q (ReplayFast.packedGroup 6 0x16dc25b84cb01ea32241578575172205cc8ee83851925243e1dc82e7121e32424a9c65304dd243e2d185b70772132c64480a1033a28ca408c4b701e911ee51980a119110b9e4a983c507722b1c1ce83c317d603142ca81870ebe1cac3a0875b0f7e16b41df8c5706ba0d4406b8c8b102212fc48782e70c6211ec2c4817d023613462978c8c88f7322c3df8ac702be322426784631b0e1e5423d84d107da138c6468aa58b0a4842173cac7018a16540c38c8b097e1d6c2d682e71912133c87c8ed11ed62e4423c827110063d72173c787158e057c2c486f302fa324c08181190db230bc166837f0e420b9c11781b704e22e424a9c3c507723f6232cc6590de5243e2b1856502fa046c64648e5823605f2469cc93146632241c288c7814205ca41dc7131925204604b8c9117d6322c25f80f505560abc5c880b31912133c2319237096218c432e86908fa70f0c33786fe8f77167438086fd073a19748638186822b0bf408a911c8f6f0f147e54493873e0ab41e74487890e124c2b047b583fa13f23b9c04b21fd1cc60b3816916890a4e00390d683bb0fdc22f405190d6031c4a94025804a07741498d351a4a01440738d1a8527013c341802503ba34e2028c02f009e345c0038293004a077468b806d1a6201a4690806b1a4618042aa855b0a2e01446928d35086644ec8bc8d410f76351c3b9860b1f620c2486f8d448bfb0cf411041dd83ba00ba107c1590445077602781dd041d10560a7851883bb001c01d803081b7017c40840798ca602da012c7d3009e00bc1498bff005e009406d807902ca06f6035911e81b70da41af81650542035c03cc0ef121d009e00b911a804b2b6402780db009e00940de87311bbe1f4c03c8ddb03ba01640b181690bfa20ec07584151aaa03943da80d9016a35d485287671bb209947f48dac804b009c0128d54837b1cc46ef807900ee115c0de804f0fa62a92398c04f0d062b620eec42b086210d446940798fa6013c03c843f087a377c4038dd880f31edc0368d7500f203746aa40798f6e0f9c3e988ff00da36ec02b8ad9009e009403c87310fca077406d47b787ce1f4c47f8dbb00ae2b64027816702c605a40188023004a1edc0d78dd91b5a179c21e80790e6642943b39151220a11b446347d38fa6001c0188ad9009e1a0c6ef80e511ca35d23e9c00715b20da41af87d30c122ffc68f82a503ea082c0718d7a9a3f001c68bc8e500612ffe56c8677009d1f4e3e9804f15b219dc0038d9701c635ca3e9cad9009e1a0c0038031008e1f4c6b8804f15b219dc5ff48118c0220425ffc1d9000e365c0718d811b0a44ec6c747d3800e00c456c804f0fa61a0c021804717fe345c0778d9a9a2f011c6e980570b721ccc39890a50fca1db48708045009e179c6dc4bff81de384a3e9cad9000e43745ff8ad9009e03bc6fd820b0cee1f4c71c4bff95b2013c34180ef1b852d160d7804500452b660178de302ca2b6400380e3223e362a56cc04f01de0a4c7174aa5892e448a3f3c5f30fcd243e0718d8491cb059488f402582c605a4012420f82c605a410780b6918f090405e4025804a00b40158dd91b5a125c13280bc900f110446341dd8bfe1db40ee82811ae912a602284a88fa70da41af87d323aa13f23f4c12702b50176024805c8c77013402e44a98bea09940e9449188aa0212149c4912245096e14084ad21462a92107c6530169017612f91f6809f013c12d8e3300ba34f42298e3a80bb12a4713805900ba386c1078db70072013c2158079009e01dc254805d08b6386c1078db70bce00e421583570a9a1ccc85283f31c92138472585eb0d320a4a254c25b1c66013c2238e3a841f083c01f8d3d000e01144724293a14e1ad2107c25b1c66013c71d816302d21a2426480b7005d06fe208845a80bb096c719804f089a38ea027c04f00ba083c6c6806d00c206fa107c20f1a7a056470141bf9c4e10dc69e405d809e017403582931b19017602e8d3d037e386c027825b1c66372c1498d8d00da01a42548e271b4e18ec6b3429380ba34f4107c1bf1c36096c71984a901ba359a02ec165009e01442aa855b00c2019403380631b1a372c7138da70a2e1804282805d15b21eec0628806837f013c10780651a7a06fc6f3806b0525083e0df804f041e34f4016890f1bce372c69e87e91c4d243e0df8de7041e34f4027806d05251fa613e8da700d20a4a107cdcb037e379c487804f06d215541af855b00c2019c0318d8d053e389c6d3851704f214145ff41bf921e013c0df8d3d00c2019403380631b1a372c7138da70c02141402e87b50fd2054c6cf41bf9c06243c0df83ed0a9a156c10781551b3e13e42738b44837f243c0278db70bce00b4028800702ce058c03c8733214a1d9c1f9917d037e13846cf82df024d243e487843d1a79243e0278067085e389a027c04f1c7523e6411809f115d23966b3909901ba3632254c047091e448a145c36906ae058c0b480b701760114135404f8516096c719804f1a7a379c84c829381c63632145c25b0d1238ca027c28b01f61a24027428b86d20d5c0b18169042e0874018826b007602d212dc8e51ace0a4c023890f11f2345c12d8085043a38ea12dcd17121e23e412d8d8d0516389c254836906be01946e58e3b0cfe391c154828108662ff268bc90f0526114471d48f9896e23946b388f906d2) (ReplayFast.packedGroup 6 0x2e32799c4bd082612ba71dc4cf0d2138ce0e082229c1b13548a64deb85862d1213fc34d04fe0c3249bc3ad030d197e0648ca68c67059c16a90708b7f033c92344a5824648a2167c14f031d023638a893d22ba38ec6f59275059e02343378e491a42068c168c2d302c60e4408c8d7f05fa17e48d681d31e66011492e408d85a6363c65a83bf173624e449e86df17ea0abc3cd822f193a0b4456880c5075a16640c3875b0ebe1d3c3c08dc7050628f40ec8163072204642c4832306de0bf40be9203027a04d404681c700450b465fa822f055e0b4c5ff8139032207643db8a3d0182371c3a6877d1c1a0a12167c71524ea457471d8deb18be2e6c65382cf17ea348456880c70b3a0ea40c3875b0e9e1efc6e38e47147a32741c881190b1205f459e84c90c3e020c8e68e32859f0e0c49d89370db20abc3cd822f074e32740448a3d0722064408c858915a205f40af8f3d012e076e3ad87770e42094416581b705f9022606483a7045e0abc1c186d902ba15dc04f87dd1b8e1d343a9877d0a3a1d043bc8283050e0b3c16880f104a609442ff81db0cbe1294319802b011216fa93dc0c5075a38ba93cc1a3077e1b7c0b28bff02720dbc3db823524ef01ac06a52758e2a457471d8d9d167949ce037815aa4e34864937c7790ea549b62648f86a1f31d6487c526b9b8e28ba934ca2f118e31ca897c4c9225d499e0e49124a26f1b5489b8f78a26b44d40039132a4cb0fdc91c5263897603d212bc38f077e0b4c36f8163023235fc1b782fd0382072c12b817d0b0a1ad42e686c3064a0c9c03781f4a3ab47543ad52618d6a0c023e5c0d50f6d18e63e58638a4bf1df43a64e1b95c6337c2ce8e1aa34b2b0c63c859d158646940c3525d8a8a05f26cec61f1b39496e2c08fd89c93187c15e8e48a4070e446bf811902fa0bf40579202a4b30fdc24e4e1b95c6386c66f52559536386c5dc4e478ae618d4723524fa23e41ea3ecc3a107462aaa3d5c7ab0fb201ac3db44f189e21f64037818ea49b025c469524b87f2415a889c36306aa0da4889524986c60d5417f5247819a008a922c083045548de16b86a4a45b232c46785dea43f0b54011521182c6068a903c38f20e2423c16b85dea2bb457471d51f59e7a0eb48fa479b855e08bc1c185730c6a028c6da877b0f3647ea0c0c283061606028fdc47f194d47de3ac8186a3df16240be51d58e9e371a8e7c09702f9392e3648e4aa39b125c22f51c9a0ae001c02090af08b9470e05f81a2a3770acc58951af854245dc15249558a9a157c4aa849ea35b0f0c36f86c90d86444e847911306dd469663c80c71585468e1d1839f1585468615882b316e9463e022917ea2fb011489f513b874244ea8bcc61f0d19386e1d18e1aa2ef01ac8ca517585862cf28aec71522b70cec59e5151a20244d483d513b873e2f9289bc0270bbe007406a511b878642d27f4c6df01ae0f0c1198fe923ae447a88ac2d706dd4446062818694c7298c4638ce4a1ff17142e086d4a1f32c845aa8f3d15093ec61c78fb08f6b1ed460980c71555438e5a688c713d543860e5826c8f6b03140648aec8d7f1afc5aa42e9871e1b7c1e1866f057208cc84b91d704d60ba43da90710aaa1c12851c463019212ec2cb84b0a13f419c1e75089808e103a83ac2b116411a7e34f85dea0af117c22a8067215d3fa6119838f004a41d41344fd987ee126211fc091047d3f2e063859d030d3ec613582e906dd3eae2d583c50e093dae092817c9c971b0c2ef4e4983c6020c1144e47814611fe25d847e9b6b18d46da4e3f846e0fc271dcc511c731c5461b4e338cde187c15e868e9c5f16640c34e238b12388a713c395016609ba711c395016605540be4e1b818e061a709c79d079d383632e80be9c070b0c0e08b4505f937ee11b862e9bd734546f3c7151979378e022915a9bbf03241434ddb825a37662cc81849ba7155c24c4dcb918e33c26e3c5772449370e15e8d970d1936ee15582b105662d9c6138bcd038208cc8324db987ee07e26dbc36304e136d605182529b5b04640be4dab8f361dea6d3c2871b471df43ce4d9f82320e440be4d9d8586020c0e0822a9b370e3c15c81cb1b3308cc1354d978cd219b42ef4d95875a43e26c9cd55235d354e2c38d529a3f0ed468f4d91870246ea121c37b04851f8602587e09a470ae46914d8f877e47ea153c07b054d363626a92109b0b12e491b4d818b0e48b26bfc391239d35ee1c791cc9ae700e48bb45bd806e45f20b0c05b0b7902260b080889aa30e046a848d3870a234a6b6c05f234535ae1c191ee8ee717dc3b948ff87ce23fa6b3c04d22b935861c692069abb162c90f4d59842e46923ffc0730ffd35560268faa9aa71b7424684832222429a6a8c5752489353e2ba87932489353640180d904d1351e1c981210d620c026a2c1e3227135062bd84cb0b6d34f61ba82b3079d34a62b89224918f15d44634d259a46177c37082d720e1348e0f3866d212d348633780be81ef061c8d380f69a3f0afc84483da9a2f0eec8d64c2f88c615b42a14bff82720ef41914b4586c60d4c0e0826a95b30a84152808b2391243e1c791c305fd234e2bb817285cf0f141dc83c317d62b1c1738c9119163cf43ad874f121e158c2bf857b0afa234a487c3b9078a2b1c1e18beb19163cf43af87410eb61d3c1738c910b46243c062819d1466)) (q (ReplayFast.packedGroup 6 0xf6c1ce83b724a949e63709206a43f0e3c0bb80a7243e0bf292acb010382486465d82c1071e0f6c1ad835d07720ed417e907b1a2a3094081809702ee4444537875b02421d3c684857102dd34966cd86411a49493e0329130a4330f240854d9b8c9a366a8e7c0ad04d1454e83d836305f93dae2c28f6aa1fb44445804db7820636da278c5ab078a13c22dcc2bd03ce18642dc82a29f572a6c8888b749e770e4c94d4deb872619626dbc09702d9351e8c191108c7f0bf43288dea85d318fc1f842d182420c0a14bc65d0df106261c78db705f904f60e082c304d9042e387871524d20ba40b183910232042c169832f1afe0bf42fc81af03120eec3ed836f04720a5c2c58d4702fa01140e98d45027a050409a8023133e14944d6429785a6058c1c8926907760dbc3ed8119065e0bf46bf85f91a2a26dc8d6832503c60a5c168418982160b4c174832f02320e4417e81630e2a49a40c4858b02fa064404b87d923da18c413290fd06de0efc613913717993cc63cf8d3c84af3f2c8e68c1283130cbc16981190722058c9348d15184a0efc6c7825705620dbc5e5822d06ea49e458087b519fe47348fa875b0cba1ddc8608f310a8a473a085c2e90e2a06240854f3185fa0dbc0db822d04a1372e7e582eb818e41fa0c4c119072206242c587a91aba4a6c8f6817d03221aa4318865123460bac5818bcd19eb4a3c69e42eb812e19bc3e9920f0b1a169c36a86130c0a0bac15591bb05460cec2dcd15904510bae8d182eb0b72031c67a852519f116e60c3875f0eb21d043ce80f51a7a2ec425d8bb885d7468c54d8ae315ea2bb469e856d0f3e1efc23f41899a2a320c9278dca82170ba408c839102d61c540c4858b02fa06447d58d5d253647b435486af0c7a18c48d08097227648642dc913505be0bac92a833b02a205648a982f5021516e689d8b751a7a1e743ac8fcb1825042e0628e691e623cbc79d802b01fa01547a78f4b021642b43a2842b0e6616e292ac2fd035e01142549133017200742ef87b50c323d5290ccaab153644de69e871f8e3e4862175c2eb01ae1ed47a186851ea93eae0c483458ca247b20c4d13b1a2a320c61282b103222c040c48bcb06ea08bc69e8fe90f39062689d8c8316ca0cec08c839103120bf40e08b64831304641c891ef19de30940c88b01018a0ac4165835b1f5606243ce8d0f19fe0f3c2d3859d0976118c1a290c10cba1e127f4c759018a14fe0c0853f030d3eae3ac8c2503224a945804e1ba306231a6efd0791f2936ee8c18fca8ce70f0c33982a10c263eaa3d5c103024205c40b68571013e2f02278c7ab09e23eaa6d1c0a120bd0ba617482d3065e368c95381a3027235145b342e98e2a44dc19d8ddf05d246ec6dd8c8514e22f341cf83771a9e34f483e8fe89b770cec17491bb0cde348490791a30a8a4a8c3ce879f0eb21d3c3df91a524aa372c1ba839325361ea48538a631c364a8431880a30ada11fc52d42e985d236ec6424ddfa26e0cec38a913b20ea377a954c35d04e14a9679e8cfea4d31b7c36e8d149b4744dc1698715254a49a46d186dd07264a6c9548a71184e2f3467892ab86ee0e846a752a9834649e61df8165027202fc1b787b70cce08fa6d1d2690e2a34540d18c2507424a946d15269a26e0b4c1c792790dba194494d86ef22521aa43579268a4f30e3c38a913705a649e468a52698346059409c8bff077a0dbc1938613046e009c0fa51378e2a44dc9548c83145e32141c983770cde02fc94d91a324d2460c8d252a9a26e1c541cf8dbb1b960e4c94d92a714e22f3467883770566353a953cd210345372e1cf8d151796348469e8b0119fe1e743ac8fca9b770e7c1c7924f1a2a29c46e5865106ee1d3c3cf8dbb079d493e15c82331a4219bc94191d7249e446a89bc715226e4a961589075234230941c7929b22530e4c16181c10ca244a45a2811d05f944de89d87151bbf44dc951879f0e9e377c68a8a7107261ea494d92a09bbf068c6d1d2a3017e19746d183930f524a6c6ef52a3879e34f41bb8a029bbf1e743cf877d0e9e4a8450a8a5b1bbe280a950c37714c6231c6948bb0a537193c3794da397964a6c6d18d3ca26f44ec38a838f226e29c46e583770f2544de38a81a30dbe0e3c89d8165078a02fc762908f0cba199c33592a10ca21bbc35486af226d4a861c78a6f184a33fc1bb80c9079e1e743cf877d0e9e0a1c5b288c7045a0b0c0e08cef253f194c135529d86ee231a94dcc25179633fc6efc22f1bbd3fa668a8bcd19e20e4c3278d290b0e342c35886f49b97345453886510de60ddc6e542e9857219bc174929b223618c47f4529b87820ae4119866f23ae3eac27e9096a5331d6494bc3a31f954a560a090732527053c9215291a01a146a947c79d0eb24a367e58d00a4ab2a6c8679254a517151c2ab84a0a51309440db8302a2bb45745345247962627ac5a3924716a94a1e0a787b703454a160da921ea5070ae411983c30cde1f4c8d78613212d418e2a291e69017202c83188c6a503194c892527f8dc608dc1b7418182be1d643be81810a3949f63da88eaa223167c8885275979a371c538526b80c202128f7c0b323dd49764ea80c51429491e25e9076a453061c901c4bd20ff41fc3af477b81ea1cb43bd45419e66104c2a08508a39b49ec79e8cf8a2bb371c5e2514d96ea371c50a5071a4d6) (q (ReplayFast.packedGroup 6 0x60452d8a531e7a12ec051907e83030eb40af822f055e0e0404f84e51a961d340c0851d0eb246941658d8f23993fa60b7846f0d620e1c01e929b06860f6c16389eb253641c4272874d0eb22a148888b66868741c411782af068629c44ea925d14a64444051875f0e821e0407a80f1050627ac260807703b20b1c114861f148d0d0e05d82af013e0d0a531c7591fd2444464244e5870234a4531446f82de1ac41c38a151836027c69487530e8211bc1dc83db05564a6c3da8c1324c63022237ca151a521d343ac8aab184e0ec493e434387a63bca0b7c03d14060e1c94d80bb02de0c9c163882082df00f41c3929b176202843588bc10ae22dd454d83ad018a05745e686db0b3e44443ad875f0eba1d843a787410f222054463816f0686040c41082c707b60d6c1d982fd1f0e1be4923827b01ea3bd423784e4a48f0c345c652118c261b42410c03d162502260cb8089070e0b1c1938089058e208406b82c70f6a351c8fbc2af1e8536ee93782509a8f00f45e58707179920861c3803d07b60ecc17640ad8eae02b2193c3b907b502260cb808883d7027c95240899a8e07ac1c3808905a60bf409083b3007a48440a9814b0f6a048c19388210d861ad42fb85eb08b6491a6a3c03d1b7641c45b28b1313d62d9c5428d471b8d41c61d683af160536ee01e889e8d7f17c42f5868a85d3199c17442ed984a2f94555914d182607d61d48dba83d7065c01e85f905f6074c0048007008a1afc00782ed1ace06bc04481eb20e207d430786c90dfd41c619286c31c961ad43338f970a9e35ee2a284f8914715642a584f8913f309c55583b11af5022601e87b5164202246419071158631e43a683ad0b3a47da044cb65113e228c58989eb01122d52923d24716c91afe1db80d107a61afa0f5c1eb16c91afe9088b1313d61afc927c09f1d9135ee6128c27155635ec8a6521196420abc58951fb8b5641e26f5c603256518fe25d806f819203d201ec03d1bd601bc0e0838f0676046431f51cf8c6247ea894c233056a09aa6f5c03d1bd600f4037833b225146fe82e80f889cb13943ca51af86c60bb413550e38dba3b1405f85ab0c16377a83ac0dd1d1541be83a8b3c80df41bc1c7806f05820cdc865838f007a01bc160833707b6070419b82c1071e0d6c1ae83b305fa41ec32c90e302a608828ced1bf07b501be19c838f00de45d61da82b707b534961c781c9239d01be0cb838f00de20361dc92a28cab0e3c35786550ddd01be1628a8500de0e3c1ed83b3166101be01e83a916422d9c888859f0ec2205445088a5071e194494d83db0dde47fc1ae86a90d5e152437c865d00dd1f3e328868c82df02840b7406f8d221a3431785df0c2e133a01ed219007a01bc1da83c322e914ee1c288c680df01bc19d919c80df00f41ad838f233a070417e8103243200f403783b917ea0f1456880c50dee0e741ae9255071e0b7c0468121023234946488caf147a1d343a887570ade0e143ac87cf101a061c0dd853b0c6213a41358271087a0aac04b92a4a33b486401e806f07722cf2037d21900de45d2837d219167934960818119147a254e1c2906e80df00f41e8803d07663494037835d06b60e3c4a981c120f609ac17e865321c7467400890b902a618241154d2580de00f41ad838f1a4a254a6bdc74d0eb249f24a9c03d076e01bc1ce835d24aa0e3c5908a8516ce44443ad874f033627ac1c288d321c6025c4a94d2583820884405c15305f904560a7851a80df0f4c01ecd251af6486408a8939127a00f490886df00de07b4950406f807a48443379219007a04546bd8d25242201bc11982a500d61bfc88f861320f646ba037c939127a202c0375211822a48648baccbd0e0e4952822c5a7241d35ee90c8115007a34946bd9044a2a30e3c08c91eea08b425c49c893d242249e26bdd219022a24f449c803d1a4a425c0b292789a4b0ae401e480b84660e3c0e0826b0c62009469247db8c2646ba339c55b0aaa145a037c16504661b7c33987db208a45dc03787b683d71c1c5b3411586720452091c2d30645045601e82b722a100f690c8115167a0cec01e4115867200f2056c80d037501e603c8268807b45d490c838f249e24f449c803d167a070408a82d303d207ac17e80ad1016068a056c1230159202e1c782d302ca49fc6bd81c1243224e449e880b027208ac95a8326822b48648ba924f007a2cf40e092bb034605ac08c81150456182493990b8a5774864927803d24aa13c49584b45829e088201ed219249e24e449e917525760704110803d1016068c03d80ad83820e3c056480b8382486492a838f02a6064417e8a3d10162d1295dd219167a493e8ba9151871e0f6a08ac7fd038206c41c7924f00ca00f485c91510b9e4aec056c0ad20f60d8c08a52bba4ba2754517814f0a3629a40968f389cd339a476480eb1e914ae67348e5301c23a4295bc6b505fd4ad634c85eb0bbd4ace3028704a2a71d3c469403d83820e3c01e803b22a54ac63838cbca2eb0b148ba52af8c2601ac0fa52ad8c0a1b42952c8d320ba03c28bad21922e9202e2bb83850c62194c0dd880b1939487e32e90c0815b02b490f5255a43232ec19c9254a5470b141ed5255a4aa2d92950c7db0c6605a4012802f004618c4058828aa2430194890528f80ca465293ccd9b0cd219b493c8d96a4ab486465d838f0582) (ReplayFast.packedGroup 6 0xd24142520b8bde09b28efc4c924b1420e6bf855721ed1e863d09082a39f166c37c51778c1245da3d0c7a1079d426e1be8571021205c26edc3a91bb541d62e086b6901301348b645b9825a166418791df030913962f586b6831b426c17240ad8aee0e1405688d2824b09bc135810b808a462a04dc01b001a02da046c04500860bf2044d1831aa1017677990751e8500f6046833b031a026c0858939127a0494044839300ba00f48f68d5d0d521abc94d8d970b7248d2046c03d024a0e4c0c6808909ca0b4c197808c89cb026c08581250f5232bc1c9929b193a15b40c691ed0c620644044809715a2317c653865f1bcd063602e818d013600f40858b9b147a027c0d1812507261ea494d8caf193a13942b887530f8220248e786ee90130e4c94d8c9d0f5232bc49e83c10dba059484786a90d5e329c23184bb08fe11f431883ef1b86187c648418d8136042c01e81a31012329c0858a3d02ba00f45cd805d078204941c987a9253634846578c9d09ca32f42b8846309761d5c36d859b0fba150c06084d31ef232d20bbc18d20f216fa046c1770119480e0088007017142861da90a0a39b007400780b4a35b167c1d88184a34b460c69448eb876223aa04dc05d076a04941c982bf013513fe2c084a10aae13fa8d0c74d1b8d456e20c845ca1970e7c1e74125a1960494085805d057a2cf288ac5ef0bd60c0a865c125057e0172404d1bb1679049686588090249432e19c8124a0b7174c2e586d49f5713546bfc3f7216504967d590cb024a0174085893d167a0eec16981e3064a35141c881631afe416c94a4125824a0b5c1b1911500ba456c33782a1241e1bfc2d390f98c261b52092cfab222a456c02e803d032235fc08c8391069e19bc90786ff0a8a169c34c817d0daa1ad487c8124a2b7432c410514d92721c2c4dc5115a19601741e18820a1973eac1c890cb00b93dae0d981b1054104961c88f6b024a02320dec2a5037a0a821fdc0d307f543f617e834f03a543e630c81e7054608a4030911ea1e3079c151505b85a6078c6a2832502960d3c8d64fe989aa16041fb84f69f573eac0d1805d1a4220827d5c05d1cd30e1c8654de787523f2a6ddc6e1222936b602180450605367e152829f0c1e4652531c58121e120864108a629a8f423c6a34d6ba57239a406e80e51df1351e2c5816323da438c31280be894b16241c884a494c7345444fc70f197520863838de680bb017419c88098216456a3dac699212a1ad23c2c1d906451dd64ba89790045076e11388a0811b0d3c82d82fc8113162c6cf405d8112042c046805d23da18f41c8929b0c621ea42c581db0112058c01e893917ea2e6c6578c9d21c615b40518ad1194e3cf432fd20b08fd0236044810b01190d3e17e85f9060102360448cbb007a2e6c5fa81db0dee017416f808d0cbe1e6c6488c9d0322162401e8255072236b45688bf5012e329c9018f3c83b702243ba81db0112042c044803d00ba09545fa8b9b045e0e4494d8c9d069e329a3bac10b19790d3e1d780c90cc2166c25d84630f090d0e12b911084ab468412a8bf483b7022402e8391007a042c08c8cbb17ea2e6c65e86d90706095411783af030232742c4819102fa2b4404b815f03b6444212bc761069d094e40a86f88113066c02ec2531012022402e83930de21514377877504a6095c16389ea84af017404483930de2161c1298a15007a280c1ed83b70685095615882af1735094e12a825700ba0e4c04487a90dde1bc4318858704a63fa212bc05d072602243d486ef0de24a6c318854504aa094c12b8775864e19ec7cb42538702027c157822f09ca49bc129425784aa022402e83930de2158c3778631253600f45e683af04ae1d6c0cb8faa84af00f45d880a10f7e11fc5dc4255811201741c986f10ac61bbc318929b0f5200f45ba8c09013e13943a987c108fe304a02ec25710120e1c12b8a6f0db200f45018383142a08bc15780890f6a29c436f83b9064e0b1c0cb8a5b13aa497479e91f502be0eb4143875b0cba1c843ba8f97059636d42a285510aaa0bfc180836f14a6359c02e825509411eae04187aa8f6b095c50a83af007a280c11782af032e2754888875f0f0211bc52d47ab8c3e08a212bd21904ad1de6023913e85db16a40c74257807a0b7c3da838701121de419382ab058e065c12b8821045e43e43d54257811200f46128b75229a0bb4555874d05a6363c3ac8a630692095a3bcc3870ef2065c44f47ab813e0e0401e874d0eea1eac944489f811200f48388d4707020abc1178a6305960b4c44f822f0702057436d851d0e421d343ad8dc721f9298e04f8381007a0bfc18081b71b761eaa44fcd1524ea2c0c531874c8ef300f40cb889e811302243bc8809821628f23bcc8090d620e4c044929b1ad63fa41c0809f055e08bc27287530ef2094c318810b0726429c2b182af2536327432f87dd0976329a7f4c03d02162e6a6b5c10b17e9352e3878bcc9013022401e82df02161ed665d8bf5173615dc6e382af0e9a1df43da808d1922197c3ee84bd194d1ed65cd8bf5055e08bc653846f875e03249064181870635ac4048db4828f16a40a3818e82df18443684089832e02243588387007a05bc23781811fd10a1e1d687590efa061c143858d243d0606157929b0f6a035c05d818113aa2bd45768ae30ae212ec3ee4181855e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9477885b501b60f2c157824b1ada3bac3b8880306561ecc78743cb961a2e4411482251ac20cdc6c98f2881b7197415883cd05660f2c06d8ba113f22db4463866f0e9a2ea440791cea75b17dc9cb53ab899602ec33e84cd01c63c541478ed2a753132c05d867d0d023bec0718ed3274b0a6c9d242538b3e0ebc79e86610ec2094a9d3c6530d21042e17a810a86cb0d941af8322a74b066406b474b84ba359a284c74b0a11445e3009116a59b408421790149d37404c21e8e9a9f6f4b341e74fb59f6a10bc7db4e8f9d1a10bc74753a39d3210bc74d53a18b42472a9cfc579210e13da9ced37f01f54e6e2c084f6a33b0e248ce516b8af645ac2db5399871a1bba9cbc57920d14e56169832f20614e4e1c6929a8c87181c21043f18c860fc29c8c0cb218d4e3e2d687aea71b0df40b847cf858a1f3a724c3351c914dbe1bb936ea36f0cd48db538b86d20094318835704dd2b667b58ad89a9f0e046a7411787fe045c0114a4f94a2148452743ab87562f725f4c3a507420e7c5f453898442188217fc2ff1f9e0bf29c3c38102e520964ab882508bd4dbe1c0936ea70b14bc4e841e1822207822c7c5930b2a163c57f53838bee103a49bc0c5126d396e5e7853b140d072e6b580e301be039c72d413d827a09b40e58620a70303bc0768e50a6ff004400380b4a6fb18542ef537b808e102a844c497211108f611e862ea6f33ff42189002a6ef405c2189022884f17042135375855e2e7a5bcc2b105662de29b9c35b06a20bfa9b4c1af26d1499e1c7826b24ce09ba9b8c58b0de94dbe1c28b9c822f136408b414989b205229b6c56b0fb94dae1bb8172a6d306cc1354a7594ea29f28c0c6310049078626e918082630784098536785622dba9b2c14102454d8e40184071dd217dc1815361a6821a3a9afc5eb0bde0bfa9aec5ed02654d6e52080a119412bce294852f15e5395672a8e8b01da3a728d7c38f235d4d6644382b311214d5e294852f1a0d4d5672d8ebb08f23a926adc5c51ab54d4e324864f081d4d460d781b1044d4d0e0d79342a69f02844e348af85660ac4457534d8a66323a08bc2d5022d4d2e2e485d70cb5460616a9180a69315a42b5856714a94d1e1ad8f8ca68b136c3608518904b20942075343836208829a0c5f3080d42262f99088a67f0d6c1a88304a67b0efc36192d6a6770ddc1ba837914094ce60339337807e021299ac0a3013e273a999c03f24d543be36f82d321dd4c962fb86b495172a2c992533186c60d54182490f871e072c2f5826b121e0d8c0aa8304a65f14a42978caca65b0b540888100a65704ec28b4a75856629d2994c0a113ed2c661578bf2960f2c1c58c4e33867638ca993c52f163d4c9654882af15412c6658c82af16154c8e2e685c10d694ade0d781b5256d48768aa921ca64314bc57b4e1f8382387a98fca7d056229da95bc5db0b924ada545c2b305622a2a268c53309a149861808699069f0d3c9304b0785660ac4583531d8bb2173c36a531b8026001c09353198bb2171c35d5317874a0e8c58153158b063e8c378431186de0c4414f531182c64c42949c38b25254c4e7f082dca623162c6ef530f8bf21ada6c6c5851b194c3614a9196a6074b8498185dea61717d40eb473b845e1cea6a3c3c502c61b7c1cc8d468f430e7c3d05309a31607542fa86eea60f00ec8925279801249e2982c009000e034a34fd0790d3e158236bc6d70e014c0e013801d01a14c0619983da85bb1a8416e52f7859a16e61d485b8a43f166c06492f682eb0df42b88174a3df05740af89d4a36f04d490f5149872a47ba888c0c501ed13fe1d79110839f46dc0e891491aaa073c27f52ff859a4b1a946c3a325194bf61b98375170544263089108a5f70ea41d88c84a5f308bc1bd87209c4f194c71352f78cc212c297ac37f03754bce1668256a5e317348b352ef82060b9270dce1b1f950fee00d801507f54bb61cb836ea5d7078c19a8bfea5d3071413652e7838a088a963c37d258d4b9606092b4a58f4b1c84d52e3a30649ea970c01b002a03423c2c09308d519161e286df02ca423c32290a685070d3416587850505438e00c801301a9191632290e2a5bf0c5427d52dd859a1d5296dc6cb22c11a8e35184dd05b94b6632881250ddd4b5e16d8324a5ab0ad40f183bb212d4b4e16e92d18032002c05b52cf84fe1be232cc3970cb14b3683e909aa59706bc0d88222a59345344d944b188c612ec25852c7821206320e1c1c3016209b2962c64f0dd93e261ef8f88a5870e7c1d28c84a4e71d6493952c18e1e314a6c0c3e507d247346c052bf8036003405a52bd86aa06f295dc4c92573187c34a41078446041c11452b582721eda959c6990da14a961da90b1857642c2951c57508fd4a8619e8326a52b0ecc949c33107b54a2630385de83bb187c0ee527d8e1e29c293cc00701a9051e1de8146a4eb1a6491886d0a4df160c35d425185c209427c4c05f1f1235b214bc3b10b3e0aec1da81e3066249bc3b0881507b60d5414b82a0a4e71e7469e526f86620aec1d8859f11d60614931c0c10252495692a8d16a4bb1974318868ca4b30a8419a925586c63512923d2931a89487e16c8d44a4370e8469e4725873e34f2083c03f2435041608281070e49486618686f903b2197468f520f84664234135920d808a0d262f781d485131d6447542858512) (ReplayFast.packedGroup 6 0x1262016c0031c9a200c09781ff0bf615647c7802c825f00cc00181ff025e1d2c31d8d3f01d635a2097c12f03fe00cc0778de9095203ac6ab412f806607fc69f8d27095203b468c40338c6200cc097855c84b707fc0018445267104be0018631006612dc0ab86030d2100ce01984b70006055c2fd825b03fe1b8c37081af0a3e1d2c3dc812f08a21ecc3018d331a32350c23b84a7059d04be25b80030c62055c722860b0d1500ce31884b70006055c0ff80330a3e1d2c30b80eb1ac900ce00181570aba18140778df2805b0bcc3a4400380061ecc1b64003806601dc09784b704f2000c12d81ff1c2200b422c825d1c5212a46af8473168509760018e11005a04bc25b803300ee116413c825b03fe11c45a1402d8066000c708802d025e12dc13c825b035e17bc12f8e290bc611c488387ad0fde097412086630b7a38aa12ec0030bde07fc37186e1035e45fc007832c806704bc25b82790006096c371836b0dc20d640d7825d0bde1ecc7088d331ab200cc12f8e2904de11c42de8e2b059e1fe425545bd8dc61b8430185df0dba1b7c451425f80061ecc70885ef025e12dc13c81ff0dc61b8436e86df035e12a46af847311460cb2019c25d00061ecc6998d59048238442f7812f096e09e412d81ff04be378c7148d5f0bc611c401987ad0fde198c33f8e2a84bb000c12e8e24895712ac6c1455d896e1a5212ec25d025e12dc13c81ff1c7a12a412f8d6501da379212ec3e70dc61b840d7825d1746390212ecd3b007e04bc311863104b607fc70c85e308e209746f2855d03a6378c12086391ac9097632e812f096e0aac347412f800625fc097825d1c4a2a4c69d425d8f6634cc229867d154638aa097c003025e0974712412f8fc61ecc70c897f161a00b42f187b304b607fc3b88dc9025e1ccc72190a50bf2403c01985bd1bc63b6a3b8c7b3035e1dc23f1c7b317fa3864016825b035e1f8c3b8c55d0ee11f8e6f28e411b9217fc13d87e297fb1ecc1f386e30dc206bc5d1c60d0aba177a551c03f0cba096c0ff836b0aa60d8406d926b010a37046c182a900c60a045fe818f018e2a8a549c1ff15252c360018b0d1c521a0c7124b0d83fe1ecc71e84a90d0e35946f280e9152634ea1e6d00d07992a4e224933892ff000c71087b31c6118e631c803291472614383897e8ff3018401f91250322447a167ccc112de0b3a12fc6e30dba17d412f865a84bb096c0ff81af0bde09722aec5f91c85097637186e10dba1b7c12e86170bbe22a438388ac89331b7c71e907303710b3e30b85de806700cc167400380060db672185f906d90bce02482f2800715642f7836d0822096c37085530dbe126430287f90006373a24cc5ef1c9e0db60ff86e10dba403c45186b484bb2d2c3838b4884b710ac1b6825b04ba200c109427983fe15742a5849b0952126212ec2790bde10ac0ff86210c06203c254918f04ba2a4c8cf86909527096c1b68212901f07fc2ae854b101e359c24d86830941203e1b5855d06b2152c329849f0d1209ba13cc25b06da34ec21b8e2484b70db4215825b04f22a4c28fc7b9100509e61b6825b1526096c28f82790866378213ccb0d00ca096c28f8ba300c209e44074ba388663712407c4331b1109e628f81ff161a096c0ab836106d60184032829f04f2039c58e84ad1c6a180c407451f86da2c3412d80611c42360c0738ddc84b72c3400b836d0dc61b840d7825b1c4a17bc196c5df0c0a38b212dc25b0d12203a12dcb0d06c201842a98063031e01941b681ff06d60d9c2ac829f1746203c3028603065a147c0ac8d2b1bda35e46de825b1b4934ae1b08367065a154c0c78d2b1b4236a46b78279095a2c72695cd7d1b7e096c7024ba3961a005c37186e1035e055c2ef85ef085e3862586c42b03fe4cda549ca93087210bc7104a939c2210cc70a480f82b238023dcc1ff0aba152c31d874b093d0db63d987b91c32154c1f381af0a961b8c2ae836d0bf6442472247b983fe1ecc21e8d3b08564ce23d9c1af0bde0caa1e6c68107991dc637186e107ce4df2300ccb90cc22fca23cc6e10dbe184c367416f8dc21b7c0b741ff83fe085419d86e10dba4c3c72143cd8dc60dac1b086df0c1a0a3c14f867487970cec6aa40038c02017c37086df0d9e000c368432b8dc61b841f3928883ff07fc6fa81571c02181470541ff9c0207fc695832b1bf210c40d785ef0c321b8c37085df0dba1b7c30f89650e0e25aa195c6e30dc206bc1f38e010bde4a22167c479220d084e1098d2f086e3842109c42f087a34ca104c5170da507fe10982171c0105860a7832282af1b8c37081af07ca17ec2ef4059899a132c34086790cfa02ec02c8f251df639743f98f1503fe3b4c1958eeb0496055c5d180c701922a4c5b685b307820b3a0abc0bb1e4a3bec775824b0bca3c0c0ab8041085e3c3a0abc1571de20194104808482af3bec30081610ede1d9c882803502ad0cae77d84cb099a200c787842f01b63bc4769860102c21dc43dc814f222e141477141ff8cfa132c05d84cd00b239743f98f150d023bec33c8f2500c24e940ff8f0f0796092c1958eea879710bc05d832b1dd62c346b9822309ce055e0ab8eda86574ccc1098f02841f092c88241ff9006083c8af40db80ca00fc0ff808480b3132c05d867d0d023bec26684cb0cf219f405d93ab086e01649d480770d02)) (q (ReplayFast.packedGroup 6 0x22241c4832702b20ccc4ab84570cfa1f9227ec3b90cde1f4c3a582a309fa16f61aa832687d30974449405f82ca18dc0cb805e84bb16f412e82c7057a0b0c49488df11760fa4434816500be18da1f4c0c90b220aac1f483e51e7a36543ad875f12461d3c3a0922b01ea20bc04b85890ed9097612e85c70c3e020c4ab45c78072247212ec5c7001e4a841c4838703ae1c74198825d0c3e49123f7cec522821eda12ed2a1071a16b401c825c8fc72d14191471da5420e2c1c491cd070e003c2e381d70b9e005c1f287e50cde42e40cb833d0fc6088c33e86770c3e127401c871c8fcb0ee47cb86ff0b4e4c723f1c5910b2a21d22dec7e30fca4e4c38985bc8fcb12fc49447e3898612fc4b747b99e7a118c06584b9218d1ece1d691108edf1d6449b471d917a253c4358d9511c118de36f91fa8bb3193c8f642cf872e194437741f9872e471a010c71d00420b3c16f8d5d2632046c31b40218042005c007801d109207e449e83770f661dd4463874f0f3e1c3c4de85d907420e8c3b788f28f671c743d6c6591b0111362c3844c8bb321240fc893d079e0aac42481f9127a1c742ea85cf0b8e003c2ec801d056234f4479922d046619641cb8651016e09ba3b8d3771d3d1dbe690887c8edb1284343849a8ecf0ab43b2c22f0e67032c8fa471d8e3a24f438a89b68e3b07e40cd88488cc7160c239c65123fd07e623981f9058e22920fcc733136e0e3438e88f30cc624141be81f90ece19448ff85630eca05c23b3c8cf0e3a23cc1178733136e0e34331890506fa05749c9832707b625e44de839d0766354436d92dd12291d963a68759064e0f6c4de83b709fe21f2399c9910e3a23cc0fc89530e9a1d6479e819710f91c7638e89bd057e0ed4690873307b60d5400b801d01a61d2e33782a48e671c744de8d21057e173c00b801d067a0ccc06991950cde0a8a38ec71d0e0e26da38ec3b5071a42c4452468f8ca23662331c2df059d18ee1cc817c87d71b5438041f983f2066c49e83eb07ca07e45528715136e00f42e385d90d7635720fcc63b1092040c2e385d907ca0b3c16f8109133e1adc0fc463b9092040c31b899f02120b3a31cc5a9265518de1f283eb0bcb160c27c45dd8182060a2dec4bf132d12a60508ed082ef12c43e3874c80bf014449e87131286160c297892e80a305dc02881a107ce0f94266845702a6017c497814f0952149449a405182ee13342de855d00a2187c38a88a88b7b05dc028861f0e1e22b2226c3e907ca485a0bbc5bd00a200e400783e907d600740bb86890b661a0c265844d129e158436e835906d6000c4b2826b117a02e431a80a31ad105de01c81768b7b00e42da81778b7a05da28fc21703a9113600b800f224600c213cc2b72139014628f803900a205de0d0891c80a300e42de85b502ee09e40b2805082ef00e42de81771b1616d413cc279089905de2da85dd0042005c007801d01aa4264069817704f309e436e896b0e1625922dec0390b7a1c3c4b545bd8072168c2db857d0e2a25922aec57d1f91147e1f383e5099a1152254c3e707d611de2d08516841f40147d7824f1ded069e384894280af0ed4885403980ae10ac00b800f010a015c0ac803880bf0f941f590e48073069c02b83e707ca11dc10b820d1f6a00e48098df71bf2053c22681531f06139c295853307ce0f944cf820f135900e623b868907ca10bc7f58fdd02a63e0401a805f0eca1a0c01c901880bf017c1f287e50eda19f480d447787ca11dc217901688ef0f9c81141a780ae0f9c23b842f0872411c0d3821f204111de02b842b002e003c04284a9043e11da254c3e707ca40d4219903c88ef0f9c1f292cd0866404a12fc57d042716842db41a780ae10ac00b800f0109015e1f283e7042610dc74d8213086e10f41f383e504be11c433e90390d123fe434183e5086e0f9c21e90370c4610ac2e785c70bb2188410582151fce3f0481d80570496069c3b7876c88e310dc21e90348427097c23883e507ce084c21585cf0b8e0fa41f5847709521a0c31085330a5614c44d6899f27460cf42c1893d214e1c3c1ab89bd0957169c2b044a987ce0f94253ceaf093310bc753447788e214cc4db8715127a0f9c1f28471274611ce19e88a488e30f941f3821304be11c421784371a5a1132238c25f07ca0f9c10984711a621132238c25f07ca0f9c1098d71089b0fa41f585b50b66158212fc25f07ce0f941b68ea308663a921b6c439085e3ab212fc43d04bd06b61979364835706ac0d68720865b0ae48c342f5818e23aa179c0a123790b3e01e890484f31b7c2d1907884bf0f9c1f2843f086e40ca12ec9650e26257a12dc5a31a81069e2f2871d0ece18dc0d386e505be1ada107c4d51af6472a0ffd3791d25055e3589394825f13e48ed84fa80731794107403380720fca016c04d000623fc8274003805a00cc00181ff101237f417a8e36806707fc00188090bf600cc17a812f10061f5c4078e00825f000c01981ff10120bd42268e00806707fc00185fb0a96156401982f309f604ba019c003006604be9368e4c806707fc001880906b20d9c818402d825e00cc00181ff0bf6359c2a58559005a114471e81571f1e0bcc27d86531f0d055e0978003005a1144700402d825e096c019800302ae07fc4048d6710063934016812106b2154c1b385590602380430285150ca6) (q (ReplayFast.packedGroup 6 0xdbc01280310c621bcc05e40e18d7a07fc1c5838701c24afc2e485db035e1adc10fc21f049e09347d9421f9dda092c77e41ff836606d4697836e81c3009484780e103fe087c0d881af0bf9087e44382af1116065c1fd41ff871607fc3b5881b015a229a0ffc1ff07aa4b2a0ffc1ff01c20e2c0d7821f01da000412486bd83421af210fc00d003602d410f808303423c044188845015a26ca418c4c5106202b44b041ff81c20e2c006801b016a07fc1ea81a11e0a06bc35e82491f751af692988d083ff1a0c35e40e18ba2003400a8d3126960384341848d0992435c0ff80850d7b0cf496541ff836206bc11281ff11290386698838b001a006c05a80e107aa3bcc9a1876a81c30f549a58949001a0054042838b003602d41c385c90bb6054c0cb90830d7a003400d80b5002a034c07049498b920e2c006801b016a0e1c00a85db12921adc0cb80d101c33d5c7f780e11de534c61ea8ff29a5f003400a801b02c602d40184d2d876e0e348474d2b911e042440d4d27881613e25fec3ad1c352e8e1c4800d036606bc00d82c500f301e49b44b458ca6127a5a1cd41123e386c4924b0d833a213a56cc199110521b60cc886c954715ec3298d410996479a549c5d1002a133486b49c38ba20054873418d831a254a4dec00d003647744dbd29b017126b68ee8985134f207c0518836933f131c2db4997899a16da04dc00d003602d432c809a932349cc7e549858afa3504265864f23cd25fe04f8eca8d1f0ae4347497982c61b741cc908e92df17440d885db036a0c8c19483bf0d9d25ae1df870f137d25963878719115622844afc5a3242525662ca859f0b3a34024abc83d018e205a4a7c70f11a925260d881b3057a4b2c33b82a0928706c40da8d8f0282235419183b30e1e22da49ec351064524d638c8713127d24be31e892f218215142a890a706aa18ba497c35106ba429c2a4862e9253214c79b49238d8e22ea382c66f0e091ac63589184839735ac0e593811ce203a4768491d814602845034499854a20bc14f436d88e20db424c8ea2922b0a947b585be920b004400380b691e704b41d4906c8e470b4c39140f7856603da1f8c6d90ade1e520bbc177118d08ee11d83f085d73f2c25f82ea80df0ac403741bf88c612ec3a087c10e5603cc23e84af00ee0fb40df48e18bd642aa46fc1f70e01236636386c10bbd233e06b8ec8917b165449b48bb8b4e1bf2456c3930de122a62d1857d0e0207dc86048a5a7223cf2451c6050d42177a44dc08100fa008a0fbc60b214e18943a540338bce07dc8878032912f01b421148938c4a18342ef40f181e241740b9488d8b4209ca444c6d521de1b3a43ec0472112103c2fb86f4822f189c047846a801f003c08b4875801e4a12435c00f262916fe00785be90d3003c9034855801e444a429c00f1c9521260078ad8905f003c4ac481d801e47aa407c00f1b2d1fe60078dc28287003c0a14113801e044a3fbc00f24691eb600792408f57003c919476d801e44723b4c00f1f451d2e0078f948bbf003c2ef4023801e008a098d0d70b9611aa02ac05501fa04c40fb473180ce1fda0fdc1fb209d147e01f851e8aa7010420441f7805607da104c5530dbe15640b782088a971b842a586dd0ab21adc35c85f709f11826304820d251d1bfe001836b06b209a406c85c68c6f1b8436f92ac8bab05f427c84fb008e17dc244840a8b9f003c137826b0116434a27ec36306aa0bf2248c04d1ace461c8b64459801e1cc401843e78e1a1c6465043d98d324b5a1a1c11923d1014619d822880430ef409c832f07b1003e0288021001e175215dc5a30df9017e1df90c0803b0ee427e4017858e4a52007c00f0342008402f876c801f066c163800f03421d2c010400f802e173c00e82bb076642e40d0833d001e1eb43d584ce85770cf40d0802107b60e343a541a782be1b6c1d88342803b0cf41da82bb034e005c00e90a106aa065c3b443e587721bfa044c0c71ed900e604488ea801f003c0d080210072017c386896a801f0f9c00b800f07ca1fe422c8637058e12423fcc1a10042017c30f876d8e1a22b231bc1a70d25171e1b585c6834f069c02880208bab017c3b641a78e1a069a226c463218d069e02f844d130a1754007801d0c6e19ec0d3880f02d6028405b87f8901f017c0cd88528ff311342ea86370cee017c4c284c31e39069e02f89850986003c00e81a71292194446c80b90566028c77c463780be1db402f844d130a1754007801d0336214c05b80a10ff22364162838904da09bc34a835d0c6e22b23fcc3e50baa017c226898509863c3478f8635138647fc2c189a707de25ac3fc86950c3e22b23fcc3e7002e003c1f2867f058e124422c45d580be17543b6c7190e1a25222eac05f0baa173c33a874b0cf247fc2c1838d2732435419c93188e97017c3a5444d80be113426486790ff21db40d347f9a3da1eb23b6c05f27261db23f2c1d70455113602f844d0e951db601c89650e1225aa0d3c1a713861c5c4a441a78e22069a3a5c70d0e26270a38ed0df0e0118de10a83da8b8f000c13544fd871a0f6a1f4d07f030d015e15b805680bf1c6402f425d87861d2a02fc25d00be0fa442a84fd058a0afc44d888d11123cf43ad874f2456066c40e44fd9136005c00e80d3002e13f41f383e5033600e440e888d112e3cf43ad874f2456) (ReplayFast.packedGroup 6 0x176c0da8335064a0c8c0a7814126a21b3c33f85a321810916019835123ba0f2404d801500361dac4b2870f059222ac77985a3048a4304069805902b2072a019d1dd0afa1b748538943211e0db401a8033077e20c2019d1dd06da00d401982b3110d00ce04d91dd0afa0f24853836d006a4a6c2d686e5001a06bc1e3815102b2055419f87a926a61f2c4858ed91dea394c7728edf09ce10f401947cb8e1e1f2a1e3d1dd01363bcc48589ac86db06642be90a70d0e1a1436e83c923ba1bc44a1908f253617442e480150bb60db435d82130aba16dc2a790af104a22540a7896f078e0af44b24895a6a220c638788aa904b1724006815902aa1174693436d8afa429c3438685253617440068015003e006c3d49353112a05642ae882521ae0db441848958ba2003400a801f036a06bc00d82fd02a620949a890d706da22524a1c5551a5e1a1c2db49179b464a72483c6790d0e0a8a47ac1650dba34b2468c8bd018a41fa461c0d113650fae1f588fc90970f0c425487f836a06bc1c782fc87d703441f5890087f747f42db40d181a20fec185887f0676220e38a88a690ff17242ed86b712861c3c43f8715120e26fc97f8db3122d21fe38a89a087f70fec068830b0e2a21fc38789bf12be0ac447a487f90fe17242ed86b70b420ddc38a8907079e1e7c3a7909b13424e5c081938d0aea25aa43fc3a3074a21fc0cc895f11050fee06885a1061606c44618351071e4d940cc886107f61c544688d4f12d735044bd43fb91860d440cc838f07f5259e138868704d1258648591bf02e5242e04f925081a31c54068487f87460e840cc885c81a3253c12d830b129e26bc485890712ce21fc1a88377036206cc1d18599136e1d343a787590f3e061c1e780c10556034414f80cb11e921fe4bd86df01fa21fc1d192f7122e0efc847896b11a225846a7496b86ee26dc3a7879f079e0aac8c09368921726bc4a7830b12d60e3c07e887f074616644c989b70e9a1d646ed8185122e04a448549b7a53a25ea4c9c25b129d25ae4a788d1135e0c2c4af88f5074225841bb83cf0f3a1d6493d8967833221fa4b0c2ad12be23d2457c6750d150fee15583fb115d255e3ad874f24491dbe3b7874c918706d40d788c2929f1c3c38a89be9293104c78d494382aa4e5a485c1b1036a06bc197812306a2230e17e88b582424ada07ec16501f921e638789b890c7161c962486187460e7c431484b8cde0a823f1c709127d0fae38b8906876f1c5c38889be8637027c0b6430b8e2a212a07ec6df078a423a01ac03506760c2c01a80310ba2176c0a88155063603f447e890b10560b34963892b0a22068c49c870d0e26251449f83c50b560edc1f54511921623f42e885c90bb606642bc886525ee24c42d084d5272e472c8b084f90d6e1b444e1855c81fb003400d831b016a00d4185815902aa054438c87150e1e1f2c28888b511960e7c0cc80fd10ad14460d881af0ba217242ed82b3013e394c7728eef1dbe00ac13e8efd1dfe3bdc35b86bb0daa14441db47cb801a006c05a8829103e2114425884f05661c940cc855d135a1e8c25b874112ae03d21dbc5830ba206c400a81af2396135486b925709f10c6e01a819d02aa0c6c1db8d5d0d7b1c6438a89b2876f172400685db00361adc1cc858b136e05f218dc035061600c40c8819d02aa172400685db003623f4485893910ca4bdc498831b0d6e1aec1cc858b23da36348b4817c8637357449a430b866a00d2127cf771db2093c7be4245802a006c762831b0f9508c60d881b3115e0acc150866f129d034638a8992806b06c40da81af2686053c06880350fc635144b788af12860efc1a887190e2a1c3c4dc896b161a26f407841a58b42350201ac035116a0e7c38c88cb0332067442b92bf103e03f61bb871511a2261445f8e1b118500d61598375029e054c0d881af006a4afc07e839f1f2234f46e88dd51f5a3f5c779830b0f3a091428e40fd856620a4078c09f1de500d60ce83b705660dd469785d1036200340d285db035e006c1cf8ff71ef63e4469e8dd11baa3eb47eb8dd70daa03f401a830b0f3a14741178231048a091c7c48ef31fe63fb40bd80b909161cd2068d3430106053c2e880770062176c45b89190d7a034407883fb07861b444a288610e1a067449c4861916e4afc415809f1e1103c601881990a6624e2068c5d10bb6236c1578ff70da203440c881990f6e20ac49c80c1013e0e042b580f081a3236c00a801b10ca03440628f428d7b4d0c0a781b1002a06d400d8bff1a8a219406886bd11b520c6387896690171c6489d45fd8b1618ea1dbc719122100c61db83390bb600c41dc83b30ba21b447fb8031076a17f444582af110d17f69a183b7035e00c41a881b510150ede01883b70bfa0ed442e885710c208bc1bd83b310c60e7416683b911061b6c0d0819b10f2205c0ae8755245517f601883b507720edc00a801b0bfa235447d88ab067a034435ec0c523ed17f601883b5002a006c1db80d102be0ecc1ce88310342066c4a486bd09fe0b3436d875b25f217f24a4c00d003602d44598827055e0314927483180620ed438681a111dd1af638689108bfb1c3446541ff89923f62018c1a100621b7c0ff83d58e261c1c4dc41ff8062068436e86df01c326fc38689b2817b22ac38488a0806300340d98015036a006c070838d12f2)))) (q (q (ReplayFast.packedGroup 6 0x2f41618001110602f416182c5112107ae0ce88c281fb0edc96440bd83d60b1c07e8001114e02f40d081ea81fb07ac1eb85d70ba2172400685db00360e2c23f80fd016a4c0c39988f905e11cce0f583d708fe15547cb85db0b92175c2e880fd2606003400d838b016a0aac3998857018a3524163876a8e67197411788ab102e1ccc41e48ab813e0bc60ed8d4883d700040f5893f11961af20f5c001055607ac1db82f12299228e4a7870712890bc617888cb116e25140cc822f10ca13fc3af878108de2492178c8db0e1623ea0f5c00103d6236c38b88cb11dd07ae16480010556003400a801b117e1af445588df01fa228c0ca80bf0736249405a882b01aa19fc064809f03d601dc9a882f11dad237e38a886491ab15e44cb48bf917e249438b898d1197067406848bf8d7a0eb47e5875b0e9e22ac6e387151167067441548ab8e2a22da451c19501a1067e0cf80bd0717058c1c5847e8fc70f0420b46bd926a1af449c43b7876e1f8c4a248a1838a44a237ac5870de9189634986250d2922760e48874807f08a401f8222913315442a790f71b6e35fa44ac5b702aa3ee2447c57308c6150a445c1630b4e135424a8d8c910f0ae4846487987324dc2438c5eb0bd21bb2436c5a30af2265c31048618b4e21821e3c4bf078d07fe2c081fe83f7000c0fd486182824b6a42ec00322e5084e2bc8212836b06d44514855871245d2382c3c30e09209e2bc91c082af0e4c0ab45ef8bd644f2245c35d104d045e24581168a3f17bc28f45c786b2171a427c6471c7d1fce22487f28f4b1b746ef44938f4a124a425c6dd26210c461dd831085070d1c14145418b2e1502422c5e9121d1e861b987a0906f165c7994831870636d213fc3a704fd20a61d992928c8b0e5c322482786d62152412c5a711b21c02411c5a70f970e341dc87ca903f0b6c35247cb91be3e5a3bac2331c4d1bae15788d08d1f046c8a4413585b204d489c4271872e09c223fc1b3036a1b7c1dc836e882f1b74976436d87860dba138c65126d1093e0d881b3109508c61cb868e83b7076c06480c710b9076e47380c510e105e605088d08003000404dc397036606bc328827123da026a00fc2b111a10006006801b000202d405c8179253500060ed84170462093c00f85870002174400a836d007a232c4c6929b0c9e0e643768845013e11fc8ef895b21ae12f43ba84eb0dd605443e58d5323963c4c20989a88f9716ac43c46eb9de61bac7804775893a4a2c2808ef30dd71a24781450182aa13e223fc5c90bb61aea20bc2ab006a4d621b6c7190463093c00081db127222dc118882b06da24941e388db1a421c344a243c7855e03249b6436d800224e425f8924849f00040ed81a304630e6494d801e83b74e4c00fc6dd049e08c400f838d11ea0f4c847854d23fe1a1c15f92e1082d007e12780150036076c1b6801f078a16ac1e38151031e0af406a43c786da007c2d583c503b608c412793510cfe43021b6c1db0462093c00081a30bfa055440d9350803f06440ed801f049e0aac15e836d098614041e3882b11b64db40648924878f0f1c3888d4f109d076e12780010592076c0d18d2108fd0db61b6891e83b7093c164800112f20f0c23f401f8462093c15580010362003400a801f035e006c46587750dd61f2c2fe815503b6206e34291ec8f9724e40d188451142353c0da839f0742244497588ee8dd7000416388a08463054c1184501916e1c4446a436d8e222602118c501049e056403b82ab00020db42fe82310dd603e43e58975098a020c4a547cb89861304041895a8dd708c4000873f0e9e1f2c3758901116648ac41347cb92ea20dc45f856b270d1bae3a087a30e7e1d3c0008537103e1f2c37588448f9706c40da81a310562ffc39288288dd70e3447a90a1102e208c31dc5951b2914de1be88c68a03093c0ac8077055600040a9836d0bfa206c4508899111e15ac1be84c312c10db60da81af0a01093e01a803126b20004006801f035e0db42c585830346221c44e853707261bac0938d2b049d0db601a803126b200040d881b306da18ec0d188a11122221c44c881b09864db4060853706a20a7c955888a8a6f03f423fc8a111221c44455436d806a00c49ac8155110e2264122c0a31de500060ce80008067066443240018342477404d8245130a08c401985c9001a007c2ed882b11fa000435d81271256042476e400188fe0d5c019882b0136261448f91dd116e35443a987c10e8215d4118857d0dba175c2e885db00360db4492846b00022a4c26685b300b224642b0870309aa1b3c4a48930800312ec0d780010496224477c863f057a236a23fc0331056026c4c2891f23ba22dc6a887530f8215d4118857d214e18c41b64245a3ba00cc2be86dd07261ea4853929b04890db623f8924848b06840cc882b116e24ac4a1891f10ca0e04847839d1686386c29285a1131108c648589a6806747740198351072608c41b883c9013616b43728245033221841e7879d0f3e1d643a7836d067e00d415e89850f96242c463817310da238c29b893686db00cc8ee83510332026c1b68825057a20c42d190c10d021572418d2e10e1e2b6442788d511f603144bf4825a3ba0f244b282c886db47741a88231013600d43b58ef284630aac118424580660d448ee824506da00d21e3c3a5074223ea1b6c5d10362) (ReplayFast.packedGroup 6 0x1e660d082f30f5a251c410815d0332219c412892d0ae20d2e49383e307be0f843bd80c70b3a0d2c3cc482590c2243441289269043068417987ad128e208412d892090430684179856f0982246a3d6c2f30ade068448d81a5124213040d082f3034a24843d6882d032a219c41089268f5b0bcc36d87ad0b36249a3d6c57507ba0f8c1f0815d01421eb241cc46500f120961d4877a90430ec43bd42f3904215bc179894d04b61c3c4b4482183322084179886f0e1e096c442482190422094387825b133120ce2d09160904b0bcc410896c8227044c011840509f1208625e882a9033108421185c1000e102a179c199033a0bca40bc40b104d0bce41085a3242615bc17947fb884247143fd42f3902e209417984c110321dec41f482592a2209441948218ade1c3c4104837910a2664415c3a30ef5208e30883068ef7031c3bd482192d206741798850902f0e841d1885e85e7130417947fb8cd60aea3fcc5c308d5109e2048407000e109a3d5c407268217dc376473381961dea2b7c4cd0ade1ccc3fd856f0ff21ccc40b8881032a2132399c7f90ade0f8c1f0815d02d60664440857d0aba221436d873310de16dc32c854f0aa216342d088591042208c43b47338e6615bc3d5482589760bca40ec57d0b6d205e2be90fa8ff31ccc38587f8901f1d3c92647f98ff2203c399856f033221bc3d5c7ab05e5203e2b7857b1f9243ec44247f9901e1ccc2b787f9032a1c2c44247f9901e1fe4428480f8ade168c2db857f033220623fdc19d10311fe638587328fef1f0424047ab897621ca399c1a10ade0664433456f899a15bc39987ab0aba1fe23d5c56f0f56157425b84c70fee031c062896d11d20bcc1e1883f07320eda3fbc3a30ef625b43fd82f387ba0f8494e857505e51dee1ef83e10b3a1dea3d5c73313320e8c2ce87ab0e6615bc0638fcb0eb61d7c3a7872b101e260c6a0929b0c9e26142a883990726496c04b8851121205d44d247ab8e660f7c1f084b70f562664063877ba1923f2a399c8170b3e0f7c1f08733096e131c4b680c70fed1cce40b859f07621b6c0af881d0ef625b47e5875b0e6606742b888388ef720742b7859f0db6057c1f183e10cb21dec3fd88c5104715c48748d288ef720742cf83b10db6057c7e5875b0e6615c4387877a903b15bc40e86590afa16dc2d085510a9e06740d088210e1e24b2410c3f71afe43dc0a9937f245d207640b81a10e1e248240bc59f0db615bc0af83e307c2477440b80c7118a1fec2ba90e92449205e2cf86db02be23ac3ad875f0e661cac2ba87fb101f0f7c1f084bb095d1fee0ce883e8fef12bc3e6876311d51eb68cd847c830b057c1f183e10a861d8c0c2456f8fee1c543d6856f0db2057c1f183e103421dec3fd89470b46203c3cb874d0a761f2c490480f8b3a249a3fdc15f07c60f841d8859f07e21d6c7e589268f5b1eb40d0892c8f5b15e43d684cd0b6e168c3fcc1a1128d1eb61d8859f0db2057c1f183e10342249c3bd85770f591fde4ca815f07c60f842ce87f70b46270436d83b1033a06842d9884d12823f2c1bb875b1c361d3c3ca897d0ae222644d147f7833a0684426894107460ddc70d897d0f9715ec4cf47c386ee386a3d6c5430ec63f2a3d5c59d0b3e26623d2c46702251e668d587988ef706740d0882c8ed716a48e5476990421c6441087130e1a32fa3a5c23306a60b641358887008a008a399c3e107c61e5226cc3f70b02046c55280151fc6136426b819f01520fac30b845e8dd301b43fd46bda6e6048a34fc5830b7d177e15a8d1685370a6c0459276891b12349a045db8ca609e22ebc0a3045e0abc3bd88308ba30abc1178e471b5620c22e7c03d1879025611c80948b930d6c848400180021f2a2dfc00110451446000882488ff000449443eb8002226a1ebc00111250f5600088d883ef00040fb43b7800222a21c5c0010b9d0cae000832a801f0004007430b80021a7a178c00110d50b86000884a84ef00042df42718002214a127c0010f49076e000881c8367000440741b180021fe20a1c0010285044e0008112835f00043fb419f80021eb207ec0010f55038600087c281a300043b4409b80021d2a03cc0010bbd008e0008022806b4664378403386a61ba4352401b88c620da00ac1ff0aae35fa006c6610ec9000600a8001006a09c400d86bd002a000401a8271001900c62d090ae801b00540008035001a0cec43f838f116900360d0819d01a200cc00680150b92176c35b83eb1fea06840068001002a05440aa83350a223dfc084892a801b003400dc1a1002a000401a838926d218c4012847f01360f54070400d802a000401a8271002a000401a85d70ba217240d885db035e1af407e824f119624fc46d86d9033a20ac0ae8385001a0e3c1f586b7124a0664981886503b60eb479e8f411e7e1d6c13b874f0e420b844a9400d802a000401a800d036606bc00d8078800300040188883112100c645380150062067c5d141eb87261aea07ec8a303d502f605292711aa100ce185882a802b00cc00a82f1017a0afc00080fd0e1603440b58b0c8067005417880bd05720afc45b8925128a0e2c49c88b31b8e1d343ac82f500650e2e05e82bf002a00041db4015802a02f2178c0bd05e200560d981b10cde0f0c15480150036348406942f1817a000415f81eb927e0edc0f580fc817b)) (q (ReplayFast.packedGroup 6 0x14a4000800f119225cc6c8898a87bb0f7c047939300021c3405ec983096a003c000856b07ba0f843188651017914262e585d3011e0f7c0d7892f096b47fc2c180010e1a14bc4d2408f80021c4c25a83df0a12199c7cb85a7011e0002284c509096b000425a870d1381142600084e907be0ee42888713011d13a61ef80010b82170c2d8870d0e2614242a189c1011e13a42d381972426220439988f68a870e341784509800214bc38685b107be220c4d281970b4e484c41f89870e6623b2274c995096b1c4c00044818c361a521efc00107be12043868947096a43042d38529126512d624080010e1a251c49387131282003c3358667096a160c06883e303f2218c31888b91b22248225ac001110a120638c800087c7160c06886ec87bf000438c835100021c34389894712820f141e1886711ba000494d892109861ccc49342f3a15e10a403687b6817b235c0528d510fee1d4a000c2f3017a24ec000870f137502f6179800f017a15dc2ba89b5272625da05ec2f307c20f8c00089bb0db6003c0ae80bd0a861d8c0cb886510f502f6179800110c226ea000c2f30002267405e8525135500061798509136a160c1ef893b071a1bc43d486a712060bcc28489b5000216ac43d838d0de247fc2f88631017a26ac00783dd07c24e4c239863d035e25dc466866b0aea029423f848112261ef43c688f287bf0bcc28489b50b0602f44d586df001e0f7c48987a903f2240c46682cd0b7221ec0b285ab1a423b1405f88f120b6182c87f82ad01a20c2c43186ed022e25dc33d80a51df90f7e1798509136a263c2c182f3017a26ac2cb83df07c213a43ac87c7252e21ec09c80bf0f6e197406084b489d31e741798509136a13a443d83a303f234f446644e985e614244da8d210c8a23c490d88cc817b13a42d382f30e0222ec1a883b9078624ec47880bd0cce1aba05ec2f30a1226d4378858712ee1bbc00782f30a1226d431880bd059e2332357c2f30d5e267400784e91b66244c45d8509136a4bfc481866b01f91abe17984e90b4e1c041af8351117614244da84d50b0648f433582f08d3f189c85344e985e61b2c48986c70a1226d400783dd07c21a7c4ce85710d5e199c1ea84e912060e4c32a80fd03ee23343778587070218c44bb80a50902449c3e244e9801e15c41be82cd02121cbc27446af85e61a7c4ce82f30b4e14244da86cb12261b04363800f21820d440d7892f0dde0f5435792ff12051a7e36086c705e614244da8583035e1bb406885658cce24ba284c2f3104a0bcc2b289ab0d3e244c284819710f514262cc812d0a111a7e17985651356003c2bb86d902ba0f8c1f08333032e21ec2cc87970f2a1d343ad922524f6233442a88f08a13003c2bb86d902ba0f8c1ef83e10a1113a600783dd07c6042427445658b4e003c2bb86d902ba0bcc1f183e1032e21ec909898f11e23cf42ce8fd0801f0bcc007884710de003c179876b001e0bcc4c7800f05e61a7c4ce88470a4a26ac2c58565137616fc49d819110f60e8c7e5877b0eb212ec3ce879912ed1a7e00782f30d3e26d441e88468d3f20ac2a782f3001e211c34f89ab0aca26ec0c8887b007a240c97b8913077e1c0400782f30aca26ec423869f1356064443d803d12064bdc48983bf073220ac2a7858503ee4302415c2f3001e263c00782f3108e1a7c4d5811b0a5625746bf897705e6003c423819b12760644415887a8d3f0bcc0078847033624ec34f876b8e2a26d234fc2f3001e211c2b2885f13751596179800f10d6211a1a5c07f236e01ec011418f8b52050c0c74277846e08d48da400f801e1c34389852f0a521c64428884d1082210c34f882c830b0ffc011400f801e06140cd8711110906160c2819b0322251c4cc84bf106d06161a5800f04ee061444183990b16058c2d391ed0aca106431e81af1aba026c26d91030a32045c4294565a3da169c31e86491aba0f5445d860d07ae435c34d9170830b220c1cc929b030a15bc17983dd07be133c2d89032830b0f7c1ee85d90ade383c2b2858b0b7e22140c8883f0b2a0e8c0c281290a361dac0ac90128ed7162c1cc81f708b61dac49783d490a7052c2fe40af8be21aea054c0a9015e008a41fc52f10ed1dae2f585e910f109de29789a2801f0d2c386800f033614a4429408f8a5226c2007c277032236341ff819b001e04fc09b8023011e1c644a3408f89aa046c0cd858502c61b7c2d38561011e17f438c894084ef14cc6c68e0d0bee046c4b189690bfa215c9bd400f8236066c2c29265001e251c4c184c3106d003e6c68e0d0bee058c36f85a709de45848e586c107aa106c234800f10be1ada049c7b70ed601b4049827701a90d2e2b4819b111620fc0af87170696131443f887c9117066c38b88858a5e24b2441c5290a5e266a43fc91b09b3132426c487d89862482439c58520d121be0cd893a90d7066c387893a90cb0bd44c748618b36263a42fd1ed1aba18f406888598cd6248a42bc6dd1116046c2fe48538e3224ca415c4bb1055212e1e28f788acb15942b38970907f066c0c8871710cd20f60cd88258e2a24ea410c58300011eb633792d48f330bcc69e8659119915be1cc858b10fa17f40258773081e17cc43c42f383421e64179856f123614ac4994733875a1cca3ccc82103420bcc3d689470f3220b40ca8867124e1dec1d48db31219) (q (ReplayFast.packedGroup 6 0x2fc32e874a80df06f465a810519d233e425d81ff14d2028494e874d0ea61d643a0806f183e1c3c6888d21040107fe67c84bb10222bec1d183450b3a031c5e282b303fd20466a3880f8e1e34420ffc0a307d106f608281ff0cb24a6c2ec835106aa203c0de871914762e645678ca50ad648ac25f80c70e9a1f743ac82ab05ea379c59d8cb918ba19bc8f9480f8e322044690880e9023176432c81bd8e3228ec5cc81bd17e507fe38c81fe8f4b217415141ff83fe068c64d81ff147604143d2880f8e1a32e23d2cd21017e32945f9865d0cd6199c2c883c701922e640bb82cf06fa03f461a41ff8e3204148f6863d0c9218c42c581f919362e640518191159e16546528d85018e1ef43ac87c705ea379c2588cb918ba197423f4015a3be07fc00a937f0f491a762978bbe8c67200411885f9072e193c44380450466059431983c12316105c691869d03661c5e42780788d5f1d3c94e45878eee0dcc1d0822f04a24be2100d29715f506f61e38ca4820b161c08281bd04022f1c35782af18422d8419e819b14d648ac3a68759109a34843378cfb15fa347c6f381e31901080608281bd0402161a1eecd2107b908061558b6104021abe0d08d0e84030e2419e8327111106f60828587196e0ac461081bd12be226a0dec811020b161c0de82010342164c4af8843056604122c9c6af110908060de81a10e2a06f41008ca512be32e40cc8acf07620bd40ce875b14761d3c1c28e1b11a6326c04b8aa28403161c10087070b2508062c38717101e08041c281bd0e2a168c5f98acf075a350443f8c9a901f06740de4717833206f22c9ccb90562308a100ca3b0562284a0dec5870556164c38b880f076a1c4c5e28b5f067a066c534809f032e00f405687070c623444952866f0fa60d547c98d1f037a17bc100821e901f1c4c5e282af183d1c5e2c985870e2e1c4c534880f10de307a407c38905562d7c19e8197064e2bec68884ff007a1d6c626874f0a6e203c67447178336164e2c981a30b0e21dc42982b30e2e2f1243bc87702c6164c119839510a621ec3858d110dbe0f0c4414881a32e1a8487c48779102161a2c9c58711022244690859310ed22462c98cb4910b2dcc1588b989103214c1588717183d161e2c381a1001a32dc44d800d110a161c440889314d522160cc8586910306742c3c00d110a2f1c6878881112229ac915874d0eb2161c426cd13032e213457e458794d615ac5e38cfb0b0e12fc69087dd018e2bf2448c19b1101221644281a1001a32dc448889b8e1e344a448c00d110a067453588911127224c12d8cea9127003457e8cb706ee257c61083a11c3633ea448c1991109222e1be8172910b0034687888511131c346894179898605e2442c00d11020b141c48327067a2d82441c3df06dd220600688119a1e1c6465b400d90220684006487d920a447a421c70719710036408800d12be2204421870b03323504265883d033a21f453648438e1633b40ce8a6d253a1d343ac8199107a210a440ccb9110215ec0cc8acf194a350426583b10aa206747e58a3b0eb61d3c6e388d31732025c5a2488183322b3c1d88c9b033a28ec1c2887f9c36329243ec8430eb61d3c4698dc7012e2f24300c65320c5003638a887f102221f451d838519722fcc65286010192166c0bb8c9b1a82132c0cc8acf09fe00343ad8b990e9e194c469809720c521fe408825b10fa28ec5f98c9b0a7602843a987410c7e329243ec19d102121ee38b88528697187415e834b2485204638a881090ef1c2c688481190ee214c15f871310f62f140cd8a691b8e027c3a987410e0e02b468886311a4219bc57d8cf90d22031c408487b8e2621be0cb83dd10dd21e615b83391cd121de42981970e26307c57d8877067a2d7a43bccf91e7a1d6c3a788770336457243bc389058a0c9c437c7071a21203e1c48653058a066c1ed832714d20d74688826f101e13fa435c383045e4bca433c2c325cd20d63cb883490cb24dc430d1832455215e42b80a30142280242bcbaf013e2942429c7131969214625d80c70ee9213617a8cfa908f02843cc483190622a62421caff1f9633f2420c6e121e920fe4e98fcb14b120f61d283a315fd20de1388ec4820b1c2c5e440018002041238dc0010e3520c65e482f5176d203e407875a905b0d4c6a2482b8b3a209606381768fef0abc11788308c670f040b28653071e08cc15c8d9b065a36ec2e380b1036618cc48a44c78af6131c7e44799a0be234a3cbc0c5018e30423cac8eb0ef7469c0794775a0fe23aa3b5c2b90ee9164e69085928e970ac41d0822f1b4e34f2399c4bf09863372397cdbb11111abe1598b188b271c2438b8cb88b0f29ac6108bc7078e33ea284c59d19f113a60ed874a8973162c23943b7872e0eda25ac3b908e60b141678545003a1c04860860b0666437a1f0c5930972118c79e80cb0cc2431a1efc233078619bc15c87d3212e06f4350861303b6221a1eec66f10b60f0c15c909722361f4c36f8389216e4c3494142f38c220bca05ec5a706a20d5c860923d0a21023e2d384d50b061b7437690a70d5a0d441ab851124764302007c5f7080d0006000870d011e0f7c00793930179003e1ef83b9001e13a41ee86670a210f76000800f011e0f7c33586670a86220a007c3df07ba14240478f970a8a47fc318847309d20ee428893930002) (ReplayFast.packedGroup 6 0xdf42ca8824839b09a413681cd122120be1c48831067a0f6c0cd835d0772246c9788883105e11642fa8114905f183c41788c32171171e2e383891f620f6a490c713150d247e1dc85108fe749bc16745f58fe618342fa491ba126182c8b344e9a14e1bbc2c1923088b30cf411441ed83da13a422c836e82870adc119838902852466012802f051718c414544e985b607bc2744915819229fa255c6df0955179626a85e4922717a490544198832181428d491186c604043b6487f8e1a21fa487c4db090d24362e2909492170ce490649098e1a305a481cf531fde038c74e49019d72038c7b4484f8d9a0ca20dac84f036923f626d86d091f7184495948f980c6019c8e5481f89b6207a47bc4bf0986310247ac41b00e923ce80691b9065123c62a38545110a46e428b48a78c0e08a240fc6c5103d09e63b6838a828709e4453826a80330064062814280332bc40648aae8017006400590e3031d191e37086470b8d23be162808891db065c0444867a2f61452035c06b00c208a241ec2b704660e248e882788d530fe422a46a38ffa44c428d465595121c2454345f58d26189433a426984de17d413444d18ab21a8c1b74143818e305a044c5ad09a202248a881a30b5a134432c876901121c642d39213119636cc76284f107aa1c4c59f833b0ca902262d680890346022426886590e3222842d687691b66169c909884b21c649e40a1871318c228fc97f8cb08287212c0b285a70dbe13542c0856108ce008c0a1806d2395022626886590b5a1da42d392130e32239c25f819101ae1a3c04446558c3a219a268c4d10e3220f416786550f521aa431c870d11b123a63898c9e91bf1c4c569483d8e3213443898533192621dc59f46398aca0f5403c866b117513462d6883d072e194416781f923da151c2c184d104660ae43d28231082e049402291250bbe23a40d144d18e3220f432891ed11be0f9c268870d148230ec5fc8cab15aa0df45fe44d18ca20b3c0fc858309a23cb4918867511c6151c1cb88e9028e49e49848639083644b246fc83d059e07e42c18f2d0a8e19448f683970b5a237a474d275229d237e0d18ec510960f542fc912d00da18e241ec5ad0ed2169c909871911422374473883d019223a446f865d238523a61bf837d147d237e2c88713193e05dc51f483d8b5a1da42d392130e32239c42686df02c6064445a883d11be13542c2856108c21eec6c683151c19239e3898ca891bf16b43b48db30b4e484c38c819101ae22d442686b91eda133c46f88bb12461b040ed88e3067e3d5a471c2c322f1237e33e8f7091bb1c4c5fb48a18e2630e2441c64d0b86170416188a11105236e23180cb0f7523662978cb28d63160c35848b591b222d456548d9818e032455047a58b4e484a196c2b904660e3c196826b24ce1a3448281c90f49235e2a38dd2919b1aac0ed48cb846e0ba2464c38f1c052316308860508b9230e482826e917f0f5445d48b989aa14540389160916f0e941cf8ac48d3f130c526424f8d3e093a45ac0c517dd22ce6598c3b21362902455ce4d04d922a609d85a9229e208c28b47e384661f8a453c0452249228e1bc837714e5226e34d851490df21bc055802290ef0cec6ce478588ba115c2f6840e86db1b7c119836c8c5718ac3c240898d721344421887709920222449c1c105864192448cc15018e2ab2444cf071eae037475048878cce18ba442c547231121ce31780788caf48e418a88728c8f195c323807890df21bc011476b8ed6035a441c6750d19009e36686c5004d0eae1d283af075521fe25f84c319c521ee6c28b5890df1db47e244c5898a12fc2618cc08d4b136c35241e584660ad483d81e51a4a21ba0f2c33b056a070403d81e4826f04fc09b48778a5e328a20bc651110d0b6616c841690df029c011485d88d6174c2e586d090a708cc15c8268909b12fc2618c96908714bc5664137826e008a41fc70d0e262c1241ec713068a2b4a1a1c395068520d6162883187664c0225ac831096a1c345b144b5820a12d401c4831820a00e42398583216e0ee4386935690230ea4407c37d1c35164e0cd80388403035c0e541bd87a20cdc82a417584e21f4a037c6791e9100e6082806f23ba00e432784cb0bb24a6c1b883930402164c4c2825b22d6025c1fb880f107a20440ba82b30e1e06f20bac83117022efc3ad874f02e9203e5cc8a3b159e32946568cb90f87469417a4593820a01bc2be80390c9e1bb426591dd130a45ac02385f702661a9c3e182ab0b2606cc34847c3820a01bc01c89851a82163404b825b04021f0c41e870f101d20465009273107d203e67e8aff19aa031c91447c3959e329465c8c8f018e0ec491441bd906a2f2201cc10500de47740de88110402203c01c82b3107a2ebc5008a990f862eda01ccacf194a031c01c480f84022044082806f23ba06f442b8843107a1c3c407484399362b3c6528851197120d65368c4f068e341a01ccc9b173228ec567803919712046082806f23ba06f442b80bb12be164c100883501ae3b242ae91dd0afa01643438703214d203e6768cfd15fe2f2405184bb1b951f4606383e8868f34a4963874f068e1f42100c19900dd06f60ce806f837a32d4082806f19f2080457d83a31f961d643ce86591a7a2f12100ccf90402307c690880e8403032432c8bc503fe3444330874a83ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c85f499b8cf602fa4bcc979087210fc75349998096102a4cbd1c9270526560aa92df0a01180e30186208a9b49f451e41f78a9a15540fb885a93270d741b183350645263e2c181f88daf09b413785f906ba1b5a4c6c137244d262e2c186ed0d221ab435381b2931325dc86b493d86a624f24c3c5311921260e59e8e4919211afe35f847e9303418c24e80e10e010f8e2b28ec5017e182c1f148598aca25bc42c497f96520b34598496b89aa12aa29cc74f270e05b429c85868f071e0c8a245098b3214220fbc1f70e0101261cc858b23e2012224cc35b06c60b5c24c494d8aca1f4c9098545013518e62b2894d0c7214441ea86a7268d21662b283e301a219244bf81ae8ce725ac79e411d90b219ca088c111023a008a29fc7590a7d253626a894c92ff09c488c43f189a60fc244bc57909f51abe357879e8b8f133495c4311912e10820dec1af214d050e11983b5058a0e2436e84b908e6194420b82cf21aa15340a185c725a2049418881bc92fb04a43d190810f6d25ee2ba936a92f340f421e8eb8912f225c4bb42d984660eec16c49778c1a25d680682a284b3096427e49738a4a32624b8c719186123a638c88e892df1704335847e8b7b0afc33785bc92db027c5c5496ba0ce486a4b4c65d0f711bc63788a36901b0e2440649658e262f9a4b1c71318291f7e1c692130a8a05d22dec25d0fbe16f2499c9330e1243124b0c70d1481230e38688c282eb15940ba8649214d0f7e1ef836c86830d04463495d859e159476280bf0c1603f24adc2cf08e6159407e85450cd63e5a180c36306aa0c024a8d1590449253e1ba837713f525362c1923f011d252e1f684569293478415149478e1a2a7a4a2c2bd0cda43c24a1c70d0e322e7a4a0c70d2199177609485dc927f028c4fa483d8cda20f20f8c1f1054507b600181ec92771c6456a45f58bea290249cc719195524d638c8a4092671c3453949318e262ab2497c70d181924b6389870d185124ae3868a5692531c345da49278e262eca492c71315dd248e3898a5c922318ec503490b91a635445e748fd8e262a7247ac71314091ee62ca87b891df1c4c51848ed8e26321a473c7131709230e3898c548eab05743aa9224916f275c57783c71539223e3188d909107028c9a7487f8c9a438243cc7131a0521be52f8f3d13b120f630b8692905f1c6447348258db2223a2eac5570ba902c616380b086870cec1a14821874622da20bc397082d12d600984b48bbf08cc2ef449386ea124a2eac5490ba90b861cc82e08f9f0e841d283a3155d19ce2b283930ce603f42a386ef0c9206bc1ea923686f30de41bb8a548de335445ca4673872603f437846478e2631822facd51173d16462c885951595176e1f78f5c88d3028c157863e88b31c4c5ce44478e2632c21a4c713147d0c5e3868bf885bb0e4c07e86ee85832dac0518bec856f4dd45fc423d8e1a32aa0ebc469047901260eb8049008a17f20f6c23303d90a2e012828b271502c6041861f08b1022636292d680af200c6a6826a8027022405882c100ae176c0098197223e01b416e40578582022405882b7123223b41a487a510aa0ed415b823307123e7402b866d062e20c418e851b041236c490842dd90aa05441c482b7106221e41da82330a3608247f082dc802721541da82b704660e247ce80570c1e0c5c32388791062367c18e851b00260b7616e867306dd0d260cd930510fa21e441e42c181120e2495280b0846f199c48f41f38e1a2862058c237016104563338078816323bc08a8089071217d40f9865309921a54348844b08a2127405880ab106a1f3c09b844683e704542fa88ef058202241c486530992072c34a80b10156185c41a81f3026e23d443784dd03c20d248ce826b02aa24423e7c38902b20c9a2fac2c1022a19642fa476d89aa160420184f88beb1c4c2998b48888f246c28d42c1822a022416084470ca64aea223c08907120b0408a8659067a0f6c1dc85f487a3053c0a9920110dd04564778089022a47e41c4883107a2208426284730ca20b3c3e785470a8a1a4430b84470ed920862d684cf0d22194426243d1811204548fc819701ae0cf4410861f07a1208608a808923f223bc2d684cf0d2219442fa476da56614522fac70d0e2614cc66d450b8142222a268c31524711316386871316d1100647e851a822b045411bc089032e035a0e6c61d00f10456044838911de20c40e686030cee100448d86750cfa08dc137826b008a1344262850b22860452285c87f1205131630f8217098a240a268c33d121510060e68089071223bc0cb865d07720f6c0cd833d0672199c48f85eb059e20920e6c089071223bc41881cd02b20f6c0a783b9123617d428d41cd81120e244778197039a0c9c1e8c70d00323d520e6c08911de0e244188919039a246c1e892f106720e24418819b02a2146c306867503b608dc93f92d304dd073604483390b5a23bc1c48831105e476448c85a707721c04335866702aa054436083d503b61a5426781cd0a2e01d422d84dd09a210043b641cd8b5a02241c488ef1062169c1dc87010d8219ac0ed8695099e199c1ea819b0dbe20bc0cb89190cba142c20d81cd012e3dd439a8563104a208444188c31246222c3a68759117a4c9a491c52f164d230e29789e69107271453c8a7b25fe2a02412c71313da2a1c5958b57169e) (ReplayFast.packedGroup 6 0x11641e3863b069210144744ac591be20bc07e80d70e32165449b875b075a031c25f815f157a004c6d984590c8e18ec16688e925f213246c34abd8a5204124d7c5c1099226ba55cc37321952a963868b2c953b18c427445678e1a2c8a271ca9f0e122a72052c3810ace02940b987530f821d5c0ae84e295472af44e592ff1599138e2718c2e953327dc84d8b968fcb187c3f24a938e1a2aea53dc70d151129e63898b2a94e71c4c55c4a6d8e26275a535c9ef0e1227b2530c70d168122863868cb290771c6445046bf877e159486086bf08fe151432486ec8e3b0bcc76246e78e3220ea239c3b9071a11cc32882cf0a8a13a438e44e389c61b9a1d5c3ab17f20e9c6314671a08a19c42884a598e1a2b524a5c411129529561cb8651114b13a44a6489588c612ba1a4c719069122062ce88a4856f2de415b424f8aa2093a23cc4791101192e2bc88948903192c2404a25874628924b7c38d21a90f8628183e083ef0d5c0fb45098b2a14223f1c5cb12dd050e9c9814285b3059c16c465782ca1f8a19bc5bf17ad08d616f8336815702ac11a45878b0a195a1a3c377068d0ab6156858694a30e5c96c424f8a92093a440c363110100d637080348d6f281429b8b8489af0fdc9c6888b0206025c26b8db90be21bd226bcdb91afe135c35b4a2b881a146a013c027065124fe49f8a2a8037031c00d4a3b8be21ada518c1550bf926367e58baa880b169c2ec86df02c638346c68a63080a0c54233898c944f0d4495e4749a27a1d22512c3b1075a2fe24e7c56b0ace273a07fc12702ce03fa4fdd28703951bc63788c968deb4a2c85945a98c9e0f8a176c4d50b5204ec28b91610c22059436e8a6308ca03447f4939b1152121c17683510de927d638989ec93cf0cd490a448b891618ba430c86124f51a76294869c93870e4c4e149d98cde1a424e2c38713870ce486a49c18a5e27fa2b4c5690ad628124dac52f136926fe1598b1093770acc4ed488391064cd454a496d8a5e31fa253c31d094e4652491d35f0c41244687e81d32439242e15e825c8beb17d465048b78a5e32623b2c52f172d16c6050896c8b1f48ac49144a78c26146a238c471094d16262a391e483e319b40f844018802145a24ec70d13dd0cde25a83e10b1216fc010810503364e4c42b83370b1e127449b875b0e9e16c4915870d179116c6500863b14a112763868afe866f4e4c19c8387064e0cdc39982ab11a22a0a1f0c589093a00842df85b10eca22dc0cd89bb0026165449b875b0e9e242c1f087091775242e48e890b122126ee31d85b0916f004c2d38f970cba1ee431d86b28ecb16c43d4811d0e1a004c31d852f178516c6386819b0eca004c2d84765802604740cd8713116d127624e85890b7e1d944dd89be90cb219452b49bf8026066c4dec92b0e1a21962ca8865176926ee009819b27261654499886512811d960098339070e169c7cb8327023a0cdc0cd865d05561d941d68595126e03143ad875f0e9e1e04395922b050a1acc25f82eb0f6612cc04e910c8ecb248c3b289da93730abc3ee49b58a662e92476c70d11d9269e389870d1a1921e6386887892ab0abc8a2449d8b1216fc010849c8b632a7c4ec83c715e1127600985b100260ce41c3819b272620fc8fc83b90b4e0c9c333866b0d021c0433d8955093a1c4c99045b1952a066c4e783c715bd0cde1c383368b1300e438c85b10b1216fc4d38013136a047431d8458936b18ec4a149a791d204741f345b18e32008446f870d023a2b522c4c9a70b7e162425a87191e7620bc79d89ac8b1312d438c85891e7611641c885b1023205f404b86ea934f008479d88df8e32237a358c52f147116fe35885bf0e262f622dfc6b10e322f442948bd5134e16fc3868bda934f1ac42c1852f17a51ac63898021136a1ac44dc8339070e24b4193880d182a066c1558b77018e12fc4d349b98f5214a42978c19023a1c3460e479796e61ccc3cb936c936f1c3455746b1955a14a42978aa90d622a9a4dac9b501fa1ea438c8bf30a4a2fc24dac0fd023a0c5e38c831693670cbc0a086cd0652185428d48dd8e26285a19bc337058e0c9a07ec71911b90086010871901fa065c5e840fd832e0c5c0c8872f0b5a03f446e49b18b9a41d2010c72f004125763868b868ddf1c34513402180421c640c881970ddd23363898a248ddf2dec50d83c718650b462308a6281231c3461d403f844600fc9854021832e1c643778091071e008427889b1078a16ac168895d0e262cfa168c12106760b0c0e08e3311920b446f588cc936326cc9974091832e26c2010c16505a60cbc09c802121de2ffc3db8091255e07a406a49b18e321bbc0c885ad01fa26c24d9c191032e004c08e89b1905e26b638989ac935f186c925448189921202359c7131775127636f8a630d820f54233849d0d6636b405a49ad947e0f1c5ce49ab8a524d32377c719032e1bbc397c52909691bbe3778943078e08f2377c1970322258211fc5290a5e298211ac2351f8903f61c9929b1d8a02fc1e280bb072605942b2811d0cd61cbc07e823f0dde4a1c4cd867903951a7e25f869e935314cc2978cd2934f4db450b49a58cde347a4d1cd210ed11b2636486c3033e12724d0c3bb0cde4cf424582a082271604089499f8bde44f42f8868c83a307448d4868c907318c4831449d893a436c2018838933b)) (q (ReplayFast.packedGroup 6 0xb94318830c85cb47fc9cc85470a8a160c93a85190a522d6a168c05505ca015438682d0861b015424e922b013e1d4c3e0870d10f62d42122c0c70ef6379a0f9c5ad00aa1da40cd81f3048a005c1c482b9096a01540cb8831061d07ce02a823f00aa07cc49942d1953e2ef45da8811171d07ce0cb8017057e01544a0883f10f215ac912874d0eb216540638de7030623b40948831066620b4262401780aa005c18b81f3096a0154186871105a219440fc865923da158c2c184730a42299a239c2b10a42339c26180a103b2032467b430d83e612d400b805505a219440fc865923da160c18685211472326429b874d0f8e487c651444d80aa1c34186c52119650b4600b824580aa08fe2d6876883e7005c02a831700aa005c4a185ad0ed207cc2ec83e70c761c3402a8191127507ce02a8017128605e41e381f300aa24e211ec93903e71c4411e417992c21c4449a40f18e32298200bc19b01e201540f9805501e205e41638197136e005c1c6833d07b60e74168892f101e24220bcc0550ace03c600b82d1047e05e4168819b058e0cf40cb80bb00aa03c449582e5055e0912078c05501e224a429b874d0eb222f44a340f1855e03c20bcc01705a205e411fc663097212d40098197061a113429b823e889b1d343ac88bd15e50c3602a85210e1a339a0bcc19b05a201540cb8a7b00aa22f40bc875b055e1d3c24e8537161d05e602a817909390b963868a0682f301540bc89bc802f0154496819b032e0c341728389096a005c02a830f907e4bdc47642e585a24d2402a82e5107e24cc4ab88bc861b065c02a82d10336195445e875b0e9e0c3438489ed0a6e2d3a186c8bd0eb61d3c9a4805514d6142c5a842e580aa138c02a82df117a1d6c3a782e50e121adc5d942e5917a1d6c3a78e5b10c90b460cd82d080df0b3403742d1a7260154499892d05a2065c41f42d18ad6015445e875b0e9e489484d8941134e12d42b5805505be22f43ad874f09ae149c90242c18b0a2392142c0c701ea469c0c141d9a0be222a037c22f0ea9015602a819700dd023e2908a4f0c7627fa02ac06f0336023c0ec852900aa274c31c938480ab023c0ec852900aa01bc297838d050a1e9431c8aa6850b2aa49528a8280ab01bc14282df011e0b840ec82c12726220c4e7852925fe0154575863915d101561d382cd11161d443c487530e821d343c6837d097e032429980f3061e0b9402a82e285832a3c1e38ac083b301bc0cd808f050a14a4168859500de4e4c1c681d90d3e0b043d291f914122844507865d018e11346f342c194264a944f441d98a520b4416f806f05c201bc9c982c10e9a1e343ac875306fa15ac2b281d90f4a47e431c865d061a379c97f8c0e861b2f844158be283b316549c988570a6614bc23982cd0752379c1868cc916a607640584473a72631ec63b8c7118ce150c0638617037d0ba654e8d9085a301bc0cd82df00de0b44170c01308e50b462ca89370ebe1e043ad874f075a031403793930a520b0434f82d123f218e432e895513810b4642b86eb14010b062b5888b0a6e48ac84d88570c722eb2142c08f1b662164579806f071a20c415593930666066c40680170fbe36cc14289dd0a521e5a142c52910ae1ccc4684237a42615442a287d30d8619bc3f1819f05d23e4c25085ed08fd023e0478db3157903f61c48834811f0b0407e859502be023c03783b90dbe035c11b82c7067a42dc193859106e20d541ab8937075a03143ad874f050a12fc17088c70a520f1c493810505d247e42d3891f0cba120444082d113690b8647788f5059a0abc6bb92f8850b163c359423780de03f42ca808f0dbe1cbc170810523f2169c32e82370b2224dc1d680c50eb61d7c3a787810e562554359856911ea12fc3dc888109660df40b9892708c2025c04e852d126e1d7c3c080c50cba0aac3d9910d050916464b288dd12c6379c3ad874f24561c4c5bb452d890200bc53189b485c327d417092f712c90b864308713162903f60378925011e29b407e880d11fa0f1c49882c18f4a2af207ec06f067a2482047c19b00df03f438c806f1a42351c05f8ec50c160b0401c8db30d8206bc04782e117e2282c97f8bdc85c303f438c806f058200e405f8ec50c161b040d7808f1a8e212c25a8d2124f244fc0608565078a14b442687650d620abc9b642c19a8e02fc76285ad0a060b0442c85830b5243fc0fc80bb05c10b06281932e80df01bc6d9871901fa2164997406f80de1c6407e8529007212d43d28b6b15422f745f78de70eb61d3c3df922b141647b42ec8631058236145f6406f84ea1c6445a859101fa14a401c84b500de176494d864f06a2023c8618aa30cba24dc1d6875b0ebe1d3c3c08955153101be29484b5007209d438c88b501ae03f4426863900de1d9431d88b680df0b7c5518a8b00dd14b6431898101c2132494588a885c3182c2d581650aca1b7c2c183e30616266c33c862b13f501be2d385651aba47b491882e100de22ea22cc7e30aca162c1cc91ed01363cdc037c67b00dd0d262d8893e81fb0d2469080fd105e1c6455e8013032226b2223c61b09921aa21a4c8df06921e9438c844708b226aa150c7e3054111663d281051c924bdc32344478e261c6459f44058572425a150c1e3066a0a844d0823906950d2641788df05be03f438c8ac50dce14b422389ab0026) (q (ReplayFast.packedGroup 6 0x29e0c88013014e05d465e8b03179a4c5c67a4175802605d411e8013014a0e6402481810bb225346ae85cd0b821aec0f38a848303004c02483990bb225346ae85cd0b821aec97b81e7166105d60098181160232ec5e583a31a7a1e743ac929719fd04962c5839902e9029e00980a502c60e5411981f31a2a2c0c6ae8651057208c420b92f7024a07140538021190908f664192f7160108d60098c5f25ee2b420f9c395014a058c1ef41818732162c0ba80a5833a004c0528181007a0cda0c0c191030107be00992c08303066c0c080a502f2004c71c4181814a07bc0bc818083df02940bc801317062adc628927b0bb21d7c622874108d2312a0f6c19b186d06ae009803d186d0606009834518a105e6009803c814b064405241438a0a4022078d103035d0296052871501e1046694c879c81e306740784107855e2e4a078c19b002602949588013014a2fd456880f1173614946578013055e08bc0c08c9d09b232441d680c502be1b6493d92f70eb61d7c3ae8c5f25f21e043958729077e2cf419a82830252150465340f1802602945fa8ad1018a16641ca8525195e1a3c1608c9d012e49ec2b9875b0ebe20143a0872b25ea18c4653863f0962006c837865d11c63242052c19d002603c40528c2500262aac38792f7184e2f941a285d916ea302406b8c13056612ec063845881e3067407840b985620e8405c40f1802602941d0837301e22c0415880b881e3029400983a101e20d142ec8a9b15c647b40518631226d03c615883a106e602e684f927a814b066c00980b90bb20292054c0131a010296052819b002602a405cc19d197502a6009819d15a232745fa8f3d0ebe0d143a0846917350296009819d0336329a048c78725de3eaa010c233077621040d982b904660eec420840503de07b40ed826a80031d3c1be938d0356000200fc507095d005e44880c9018a2bba009c0130e32005a009c1910025005e05480b9002e004c0108091020e007c4a14021859e194432b82b9235d007e048801f020e05e405480b90f5222842d788d90db60292009c7190025005e38c80170042004e0488013020e296205cc091023102a605480918e32005c08380f100262ac404887a9108502460788013020e237a00fc107002e16b43b480911e760f9a009c0b902861ea400f810703e6250c009831683e7007c08380b902863cec1f380a303e60e8c15982eb047907ce05c81f323da18c40a18f3b0f52007c08383e7014608f40638d850f7a0a2446c4143803e0466083801701231c6404840b9803e02a6083823e811f031c6f381bf0ebd007e083801f00260c3200fc107003e1e94186401f8152041c00b85bf01723cec3d4811d046a023c08c85fd012e050c375801f03a714945cb414389861c644b9408f811e218434e40b9802e16fc45e875b0e9e02a408380b90c7648ac0a185d90e32286a0a1c107002e25c205cc107002e1c645bd40a98e5e005c083883b0dbe05fc0a187d30cde484c3d283c310b6153c2a281f302320e440be80a92406447c0e9836f047202e40468047008a0cbc28093312646437a0e9c4790b9102a60a187a5020e005c41d882f097e031c0f992130a8a0e4408c817d012e00e42a787d3078619bc2ca84a505a20b8419d832f02a243fc99690ab03a602a4998830523ae0b2c15585b907d20e8c32342e187220464930836305a60b5442490ff057a2442168c1f309b2041c38c89aa83e7041c9c74143820e005c168883a820f050c0f981070f52005c4e2802107c22bca083c1f3020e005c0cb8a9283e70b84397819b020e07cc0a1838d002e1bbc915874d0eb222f42df92a5154907ce00b895c8287041c00b814303e62714010883e83e707cc0a183870672435411a81071282149c9028877098907ce00b8143070e0ce486a85bf046a041c430819b1265050e08380171185041e0cd80f103e64e4c00b8107023a1ea44ad89c3046a16fc34e8af310c2023a083c1f301e2005c1748143020e2a320a1c2e903e60e3400b83250b7e050c9528b08864b07cc9c980170a5212d45c08b7f16fa25a48fc42e981e207cc1c69393002e0ba44e48ab515660f1c6c885bf0c622292174c1f32726005c47b838d0a520c942df87a5129a310c51082e918910c9615780c50c764db450f41f383e60b864e282d18a5208d20f9c3b9002e23340f982d1216e29e2168c01711cd07ce00b80f114e648ac3a68759117a16fc3d281051bb607cc3898c2c83e7005c19989a503c629e2083c0fd05c103c600b8d21004101569948b92802f0b440f98055002e250c25a81f90b061c64226401785a2015411e805505a2041c1f380a301e2005c0f9832505be09048f686310092079c6c287c50f4e11ca0f3d1ed0c7a0e6415e82c105e225140f3861912a10c9602a801705a2041c0bc922b0e9e1e7c07881f3064a11ce38689a911b239241598ab912d90c961f385ad047a223c1874317a65e1c449ab430f857a160c4c586ed099e1ab4353861f036103c6168805501e10296052823c820f1c34168805503e617640bc922b0e9e005c07882bd047a0b7c12088630c9e1bcc1a98351020e1e7c3a6875905ca24ec18682ed12da1c9446c430d8a5200e2172cde7252e318a083c33503c635141928107028241ca168c52f002e07cc0a1939303360b7c4b7833d032e0544199805505a2) (ReplayFast.packedGroup 6 0x4c66b4257802632f211fc013160508c60098cf08447004c68a421d8026309a10dc0131799082e0098cd8840f004c66541f38026330a0f2c0131801070e0098ba6816f0e0418d4089947e028464f402187760ad4010938b04664b5402281b310820224131867703c60cd41114089866a0222047c6b90d4902262ef92d5056a008411987ad008a06cc1dd82db271621041c4826d248e078c1dd82150cfa187c10b83d901120a3c401810503861da49cf80250a4a3232012c70f0049011632692e88043023c01083530bbe4bac43e40258e2a336a010c5df01160ad4119802104d6011405b40218c621934012802081f7241407d41c3a03a10b4815417d8dc21b8c03c416382c6276c05189e282c7027c0508b0e8237141401c411786a24592078c2c30ca6070a072cd2124f103661618893250241ea01ec013007a07a2047c1e906860b540f24049833a00a2015c013173632ec64e879b17e900a60478769002607a40c8802b011e01240ac815102aa006c2c98db302361e9419f8e0d04aa086c30f820b1efe37c46f78f991fb63a5c014827d200e03648a591a3047a0f3c3cf80e5201610fc0758ba7055a30f2072c67d05de40441408f4c81b3004c4c38cae811f004c024802b02a2006c2c98a3101e2023c30f88b0811f47b46ae83990b1607a400d859301b236349188f2d0136176428d920321ad012602487690026006c2c98191009207a43d282551b66023c11f81f2811f004c5cd8c3715a232ec62f8ca717ea0dec117815f07521b6416682571bcd0126015815902a206440f4801b0b26058c2c58049146235748f6808f09aa363435380d9022e12ac072915b035d03963f38687035e146c07286130449023e6ae802b14620e642c5815103d2006c2c992311e5a026c28d808f21ae1764901408f8026162c6ae923107323cb404d801b0b2600ac0a891ed0be21aec26d85190b1a058c91384ab1462025c0f481910bb2039419a817d011e0acc6a5408f802632bc5688c5f193a329c2b6808e82fb004c11882d1262e0f3c3ce875905310396009823505a24c5c01a83cf0f3a1d64387928d061900d600991ba805700d43b481e9006a00ac00d85930f4a0394706811b82fa046a072c2550d720a847fa821d205900ae01a801b0b260a14160876903d2006c2c987a5023609547508ff50542084434482070c323ef48158fe5005603948868f57060e4092160c01b0b2600d4142861f0ed207a400d85930f4a05f41504285850a40b43b4811b8b4e1b7c0b186b90b0a046c26a8d8d09de17dc05e85d4850b1da4816817d8b4e1b7c0b186b90b0a046c26a8d8d0b0e0ff426c84ef017a22ec7ba817c806b35748f685f10036164c01a814f02a617f4142832501b2363214cc70f00260c5a142c01b0b2600d40a985fd01e2020c1b740359aba47b42f881e900920e642c581910036164c0b185d906da0f1c0a585fd01b203c46c692310d760b84341881b0c420a1411082c105960a0c14a829900690b866ae801b0b2647b42fe80d91b1a48c407883c705c21a1c1c842e183d2012400d859304560a241708770878f47b431e85d91aba17c40f480490732162c00d859302c6056c08d8fcf24621aec04d84db0a36489c255900d099e0e4440d9388872325e4160436d8036164c8f6836d0c2e162c1cc863d013619dc45d861f06dd0e1e7458fef01d63bca1b6d1ed0c7a17641cc801b0b260db4343915b08be0bc42b7436d8036164c1b6814b0bfa03c40f4804904560dbe11a870f05d503c62d3885f01e10db600991ed0c7a17646ae81e900920e642c5801b0b26056c08d87732462117c04d86870cf208ac45d88b0864b48c435d869906490ce60728f42864b1fd428d42558026095218bcb0305ca3402186c01315090bae0098b6685d30c1c4ba42e1827e435a168c01325f90b2e7458feb08763fba160c013054e3242142c631012e44d4142870f0026309c5e6871f24350a9e009870f19b10a8658382c91fe90a260098b46850b004c6578bf515a2324464e80c50982176a141c90301ce03bc735427f802632441588c0083d3066c0f4423580262cf2118c013193a2b446538851197907a60ce83450ed208c40c883950036164c0b1836d0b4e36cc15c866f0e0a4c4c88d4027854e0cd40f485f9004d08c60c883450462388c059868f22921dac35c8153111108c61a281910036164c3b48db3046a08c411e82b1047f1c5408cc01318a2320c67f8119157108f60098715184908d60098db317ea30dc65d8c9d15a2317c36c837f02be0eb41668ca708c612ec7e588810eb61d74390879104fd08c600981f38e2a2c0200dc013003600f60ce803c83db1c2c5ac401b833a006a0bac1750e0e1c3c59f417596d21c545a0412d818e4822092c6a10cda1b3a00dc013003602940928c2b03da004c0b187150e1e314462983991a8e17641ef9213156e31146258b830b1a04b405184bb05660a12092c013003602940cd8c370e2a1c3c628812518a5006e0cd81750e2a006a0f3c5730eb61d7c402872b25ea4974258417580361b943b48175032208d20bac013014a2cf4053c66f07860af4150401b8322029c0ba801b0e1e08d200dc70f0026029400d8ad081e3162c0b18d5d23da48c408b80f08037004c1d88ca71f961d7c39585d9193a006c4c1418183c649620bac013113d)))) (q (q (ReplayFast.packedGroup 6 0xdbc2dc82b525fe03242b6874b0b061914226416d817e19ac69085ab0aca0b7c0b680970fb20e5c32882cf05860bc436b416d82da16b416a85af0aea12ec15880c903b105b60d38ab902da1e7c25d874f253a0b820d3c2b104aa0ab41cb92ff05e2150a0b6cab912fa1e8208cc19702f212cc13e84a500920db4050929d03de1d4c6908741066e1f7c31f40f187c205b40788179094103c6261858b023209ac38784c305be01242df92ff0a82069c55c879f0e9e4a742e481dd04c61e8c3a0879d0f1a0b341cf8223062e12f40788479013e078c07a85d501820af4337894881e3130c16f80490b7e4bfc2a081a715721e7c3a7929d0b92088c0ee85ab078a18ec131816501e2268c29585210276002c0498a6283bb132404181dc834f130c15889a30ba904662c592f70e1e1484111811905621e942ea411985be04620b6c3e10b160cf4163819704d6057c1d4819b02f216fc250837d25fe0b3497b85410a4213540d388550f4a11e411187ad013e167c27f874f0486231c0b68ff70b92040c486874889ff204c3c79218848705e4250837d0f0e090c39041a782f21284166826b0baa03140d38223101a035c8fb8478834f0ea42cf84ff034e1d743b08791102a4b3a14fc117053d2226387858690f70b2c0648284806b00d411a482f8fb220bc2264879818a031c14c41ef83de129229cc15d06e6027c29c487786623512432c7070435218638380a88a6f05e429b84a490af0ae485a41ab8e12151426183c7070a06ac2c6876910c2484c6d9805f0ace0b2c14285270cba1604064859710ad21863b485251b66149a0d5c30909860f1c1c285450ed2484c14283a70356149c42e8581097e21842628e1b059521861e384bf0142151490984c31d8a02fc42582cb00561b1c3608667018249e425d8079224a1e6415580450c8d21760bc817083570f1c0d5885d0b02217e292856690bb15143b49213050a0b2c0648597017e1974261838510af05dc25f41ab898a4bdc0d5484d88c612ec23e484992ee1fd2296c52d0e0e36cc11f48438e0e127241fc179009220ee4d181a2906b012411a83250566353c1d183a507420c341758d21080920be051809f06dd1c4e1208712905b09043ec809f1485206e1019360902f062440b47ff993e1c1c65041c98fb2072202ac7d900aa027c51a41c98e1e311c15b8ce7176a0d1c52b4189904e012c9cb408d811a07240c447e78e0e28fa012c02519261c1c64a41cd8c3207321d7c7e7050a0ebc12b47e7874a0e8410e47df866e0ac425247d98142028c1ec47b9855e0ff23d6c6db0db2088a3d3c337055a426c2a1479b86ee087424e853305620e847db479787324a741184171894a0f1c2c692ff0acd04261bb929d02e212cc084856c8f1701048b747839dd21024020815a8f0341f455c477b864a028418d47738ee610fc2198eae8ee73ae421b90468ee314147d3476b86a24aa2375cf87060a17cc3754369865e36ba13bc36904ed1d962be88ac831f0c1c86b84210156001c0c747559d1e10f421b8ff88e673a4c21b90028e5f143c42e85608e534d04455465f8cbe4a5a1ecc729138e06641ec47298e5227dc3998a050e1e281c39789f30f5204744ff852514011cbe39489f707b21c3c503895f13e20ac41d183730e5e0f3a399c7290e2a27da397c79d0eb24a5c4fe472983420f6238fc2bf058e101238cc3ad018a1e0c93d4713923a027c52b436786ce000c17e4711880a0324160434b87120b1494f41e38e9e0ac41bb815d013e371c29c84a0827300a40d140cd8776078c15e813925d649544c982db019a47cc1a581b28e1b1c240d1446f88de0b2a384c17900911c1635985be8de711e438a843a8ddf17b42f986948dd7012c20746e787c21c5411a46e387c21c1c17546e18e2a1722361c4210ffe229a35bcf3d08b11ace38a83c68d630a1479e82ca88a3114402081328d5303141d6922524be2552009c0130fb11536009854c8d4b004c4bf469f80262d7a2e7c0130b9d1a760098dcc8d1f004c8f7465780264bea32ac0132585191e009906e8c7b004c838463b802649a2315c0130f1517f60098b748bb7004c55545d5802630922e4c01319dd16fe0098a6e8b73004c66f4535802614d22d8c0131a0916be0098be48b5b004c5174595802630aa2c8c01318e5163e0098c688b1b004c62f458b8026320a2c3c013190915be0098cd08adb004c672456b80262bd22b4c01318f9159e0098cae8a87004c60d454180263422299c0131a1514be0098bc48a5b004c57d4529802629a2293c013196914860098d0e8a17004c56d450780262752280c01315c5138e0098ac289af004c55b44c580262b42261c013197512fe0098c9c8973004c64844b580262e0a259c013188912960098c368943004c628449d8026314a23fc013171911e60098bca88e7004c54d445980262ee2226c013176110ee0098b9a885b004c5e0441780262ca2202c01316410ff60098b1287cf004c59843e180262d921ecc01314050f1e0098a3c8733004c53843918026291a1b7c01314a50db60098a228687004c5ae4325802627aa18dc01316990c5e0098cfe85c3004c52d42d5802631e2165c013194d0b060098b54856b004c60442ad80262852150c013183d0a660098c12850b004c5fa428180262bb213ec013189509ae0098b0084c7) (ReplayFast.packedGroup 6 0xe4438a8cc487231c3c1bb839f054e0ac41e7879f0e9e4a74663810902d6009437291dd0aba13fc2998059017e2b5a153c02502122fec94e874f0e2a1e7c6018725072109fe31f8cce81471c5460140258212257c3878373198e09fc1d18025054e12dc66782b30146372a153c70f054e336c2d7825f02110dce084870f034a16ba153c70f0b5e04242d0827f004a35046678cc70ae618d4051865e84ff1c3c13f810903322b72012c27f02120f2415391dd00490a9e387810912be2ea213fc95f021305e41e480490b9e032c08482b3054e1c54131801d10b20d1c2b74109854e1c5413181c3019618f41e4865504fe0e5c2e7837302f207e494d85630b061e4c084465582f2295231ec3a107460794690850a8c7718ec31e86458dee1c3c01291dd172118ee31e81c3131e18ea31ec59f0c7a1d6c322870f126e12e40f28289052e08b2322c70f033a032c1c083b10342386c645463d8e9e3544065863d0e1e066c25c463d8e9e354428e463b8e0e098a319c2f5040d16be105819919aa18cc64a8add0b5e032c31d863d07ba4bdc322463d8c662b7466a85af01962d2c19a863c8c8b30fc79d80248c7b32541bb83a3041602e460282bd0c7a1d643ce8d3d004a47745d4463d9bb2498c717463b86ee0e8c6638e1b199d18ce0d0820a8b5f067410545a98a8e421a1fdc5a107f5163e0d790ec840b18f410e830c82c30d441a9820502c1161e76785051d8d14fe4cb90568a6720b43f8451d833a032a27fc377079207cc6628bfb056203143878cc70b4647745d0822f08ca0f746d9805f0072197438c4465874614fc7094391a3ba2db2065c391034228cc065870f1495061e44688b90fd9032e06581991399032e522818707ba096c521895f141a3cf4065875f14921d04232418792be28342d1805f0cba29140d08a330ece1c544fc91dd1491032e1d6859d0196061c3ac879d0ebe1cac3a0875b0f7e168c12d8a430962391c32e89f91f424304519835d0562278431f8ab90586025c83d8a1c88cb477423483d887c7118c44043dd87ba315c0d0858e87bb0f7438a8c6a87bb0f8c1ee8a2887c7163c2be870f18da07e45c4895f05662f7c1f18d4f18c90f8e2c7870f18da132c2c787150aba31aa1eec19d0b1d00a619e833b00510f6e20593ad08110f0683585f701c213bc232840a83030eec0c042a18cb61a320fac3c101e303c42d781b70bfa066c14c82ad0aee065c15685db03ea4892078c0f11b660a840db819b0bfa0ab404f8525015a150c3188635056a005429581e487831c541424389871a20c21a5c36d0b5a4bdc28341e9a3a2045a0dbc19b03d206dc1dc83dd216e10120dbc389058a20c40cb81b683d30e241628831032e06dc1dc8389058a20c40cb90b7064e05540f4801d0dca0f9c13a8119077242dc0bc83a7061a105c10e920925fe232c08283430eda247a0f4c179069607a41cc83b9216e0c921a5c6f707120b14418819702f207a40db430f836e007437281970ed106de0db822d073106de0db82db845a08fa0dbc1b7059f161c116c707003906de32b868f02f2007436c86e5070a1c1c4218769059a21847e58e1b0eb608c43a787870e42371c171822d043606dc1a5418d86fa063210ec325082e0b04407831a83630c3406382c0828701b487540f18e0e0872047c1410d8a0b6c8b0808e803b03c400e814302f208ec0f482cf0cc606c2167c0f1003a050c0bc823b03d20b4416782ab0c8e08cc52842d185a212941bb836c85a30dcc1be83c6859f00740a18179047607a4123c41707ce0c6c19282350f02231a11dc17907fa0c6c41a819b064a0f9c20b8197061a0ea440782c0828703c49c9870901e200740a193930345073e18692970581050e9c981790092050c0d8c325082e0d0c97f83e68287050c9c981790092193c1f182ed067e195436981b91c12381c32c803505a2073c1e78fbf0f3a0b3c12386a50a39050e9c98234803b03c400e830f02f20f6c31982bd1a4206443279393059e1534431809f0782050c35386ad036206cc11d81cc82871b4c1679231007205c41598ff71dfe05449bf8f9b215e050a1e0d39303220f6c69083c10c660b3c2a6886325360d5404f82bd05da3de493a80cf02e20acc7fb8eff09fe056489f90bd0c3e0512168c2d1078e0df425244ff82760bb493a851a87b7064432c939304aa05e41ed85a9017e3b1494d886302e248c432e869906e2202c1e786d50f3e212c3a780c10f4e1d2c23f84b507b24bfc21643db82f209541d781ef0a9a05741be83db079e1e7c38784e9843a14e410d43db875e09542c682cb04ae0a1443d843b059a198436d873a861f03c400e93930e190b3e21d870f0435046643c84ff0bb500760bc801d0163066c024401d81e204640bc81a3071a0cf4163896f003a0f6c1ae830f0cc6194413782cf120a13a479690b90cea02c471d430f83460b1c19e80bb105e0c3c77944ff81920a02187c0d702da21e476541a7872e194416181f9059e15142c186d682db11cc15785da823303c40cb811905be01240b684bf059621741e380a10a6e1d343a987c70f824a8c31883e304ae487c187828482db05b427f8889034e0acc387839904364bfc328830f0a6513fe27f88888b231c3c05444ff834e0ac4121c70f0439069e55c870f0f3e1d3c3cb416d9a4202fc32e816d0b22)) (q (ReplayFast.packedGroup 6 0x5e40b2801d02e21b9426a81ab012612aa131c199032e198c06682628cc7065c0bc82ab006a08cc690865f94a21da232ac6bb0d361462322c645087e07ac74646459d2200947fd4487842616a42d0848726810bde2f5860510da15e4839923907a60bdc2f7463d8b4223e231dc5a114c518d62d484768c6709340824221a01a08822e6c34f0b9a248a30ac5e50bf70f2438787150bf608c42e4801d1b66216401c85250ad917ee0cc91dd0e2a2b940ce83790e1e33cc4af8c0b05620e84670909f252d179622685fb0f3a1d643878bb512be2dbc2f283a1131917ee226870f176a17ec4af8b6f07420f3c0ce894e8bf7257c22f45e583322a522e7c26b0e0e267c1f2823e8a573e7c282902688eb14ac82843d3899a097a163c1a1058b065c16382c507fa11d4186871f018a08bc15583d30336173c8d083248b9f1d6414388eb05d511d61029393058e0f8210ec09f016216fa102c197058a066c05d85cf057e0b1c10280d708ea3e8438f8179061a0eb410e447580e61f6432e867b0d023b5476884750b6212ec4f28a7f0d522c42102c19b058e068438f81790409173e0d082c7063516c658d84bb1639119e23380b4888319a4220456b8ad61794566456b8bf615ac0ce89d10c2a2b8494e87530e8216c457b91dd1106173c31946158ad61c3c30a45b18dca15ac0ce89d10b622be431a825b15c1173e2e7856a8c6b15ac31a85cf85660ac454b8aa70b9e257c57c4635a53a1d4c3a080a10dca15ac2d88af90c67257c553863f15d1185612d8af88bf71c3c57c45e5834215aa2e7c56b23ba16c63858af687070e141c183d88b5f272c0508ac882cf05a40b383ea8b4b01041ed456f8a8e22148dc84768307340c4af8c14803f007c0c1455f8e2a297229bc0a1018e12ec079873d0e7e1d643a7834186823f2a29acf130a0a3b82097c579025d14ce9969061067d14c62d081fd239514ae2828fa88a473ff4217900283d30d741a881e88a3b20fc2ea450b89be13642d844ffa03a10f62179024885710ac29a43f388560fca012c43d004913062608024897b12f401244df8a62009221fc43f004913662958024898b148c0124437886e009221ac435004910ce2198024886310c4012442f885e0092013c13f004d0b9617a82e489231dc48264219923a12420b0c21902c102361c7808c86d74a7429b427786d609da24bcfd50e51093e2af824e814b09d40524045858601121d5cbe907550d9e1ac836688a317b422844958eca05e20fbc35f03ed005626c801487bf34841ef434785660d1a185c17d061511060be886888731c1c65543c18e1e1c5467943398e1e1c5468142958bda26620fec5790b4220cc26a93970c2213e486b8007078107ee012875504061cca0f5c4390049062e8b084d510cd050e85381eb0dd902ce0128fd5008e123c09985ed0ee501ce039891514ed01ce06280c7163900b626184c511a6460c3584003809a23fc80686150e62110401681fd03f60b9c02688ff0c2a01cc2fd80030672022c01184b9016645f40a184951f1642ba0a1c4dd09be050c38b40b3809a0ce425c8489092e01cc04580230c2a17ec05987e11aaa21d40c58179240204040ca814309be0a5443944b9a26600f489240318c2a01cc0184339805a07f402688ff03f61854398900d08820a0e141890306723a2a1c3c0e71cc90b9e1c382e71ca905ee0bd80ba89231c4c5da447b8e1e338a238c28f0d25117e159936688bb39f473f80e71cc5104e3878b1687df2c3c1598b3482571354095856087bb25e422f8024876f3f34361439f8afa05e21c8c003100639342418a62849b104c01242498e2a0b2a078c0f10ba9083e10782491dce092c78b4249849209347e34373921e067a173c0ef01d23c02153c199032e098e00e86e51345082e248826c840f11743b9802482d708d4066c33501990426238802481970fbc01240a383360f62012c025014605ac64a84b90196096c64440cb814600940b58c9505ce12e42d190c11916197408480cb040e324c1c2882b04c5081e0848025014612e40b58c95040e168c2ae82e708f60edc1cf4207804a028c25c816b04b632520b5c20b004a028c103816b19262b1c31d8c890972322c599825317d60af4144c4cb0c9e262a13fc5a109aa084c6a985e482d709fc08480cb0aee0e1405180250972322c6a084cb0b4a05ac3ad874f100a234c0dd8097107109fe0518025021211ec06584b91916234c3a68759033205aa103c0a3004a12e4103826383322b1a105c0250146066425c4207814600940bf82070eb605ac6454207814600946468109019615c425c874f244a19120f9c653099645aa0c3c5a12126061a0f2c0a12545028e0d081090196028c04f838103ca1d6c3a788d3118e098c9c981f283cb068414481970a1609fc10582071bce3cf41ee80a703c909fe0d081970c66142a0e8c3a91c35070e0e88eec8213066c084416b804a0bd45634109804a067425c40a3836e070a012c0a30212096c01240a386e60096084851d054e0f74012839102d6028c94e87530e820284158863f0e2a33320b5c10923ba4a743a9874101420094387816b180a2de413f416b82d604242d183bf0aba0e7e02c90c087230a9c1ee816b0e1e042466385a3077e430438a8cc523ba15742998058854f0ddc1cf82a705620f3c3cf874f253a) (q (ReplayFast.packedGroup 6 0x69e05184cb05c612dc01d80a30226067400582ab00ae069c06f80730546061c02c41a78146044c0ce800b034d061e4838233053d047e14b80df1cde10bc736407185c612dc01d80a3022606740058071160e01cc26591dd023e13540fe411f8146044c01d82e300e22c1c8ee84cb001601cc2bc84b7033a0aac27c84f7023e048480781e904da17c4320818703fb1fec0d34187833a14440d34071863a15e4155802f13120c44151801100e2168426a882711720f3491e81fd201e1cd434c846b090a061c136817085c7030425b80a30226067400584cb01ae257c02b81a6852f395c2178e58834f06340d389ef04ab1c2c4f641a79042069c5a881f38e162d3a0d3c377253a02842ba874d0ea61d643e387410f8203cc0d38a7f1512118c426859b086212ba0d3ce1b11d62d620c6cb3713be29f459f8b2f166a0e140e8406394ea018c59b89df165e2cd49b781d080c70acc41089bf13764cec70d8b0e80af1ea48ee8a75034e015c1598821137e26ec4078b0e80af2cdc4ef8b2f10222cd201dc0a3033a002c02b887d00ae002c98280a309960aac0518057033a44fc005911f00da00ec103865303e61a442f68602807700ec93540578146044c0ce800b00ae056401d939d010a2414265806300e6257c8ee8255018e063459b42758e162d5a12aca7d04972a2411cc70b150d018e033812500c607c479a8f63085e14147ae80390c7a11420f8c4331ea104967b484331ec902ce7b2842f1ebd009e01380cb1635015e09280e701c6028c089819d00160aac0398057120a07c405981a5084102ce26582071d5a10bc8c88ea480af01cc07380e30556262402b8d351a6e081c756842f1d4a011c05985ed0816122431d81ed89b200e20c6c1ed16ad015e2658919017608cc02b8d9f06a2132c11c842f031a3a9a11cc4cb1d5e063633e8683065a483a092c0a3033a04940778149099624140c681c3804a10dc7ad828d1ebd06368cf87d70b82435c0b6c4371ec9052601284371eba3d8c7b48047231a0694321412581460674005812480af08cc2478057120a0d446cf41259a3a346c0928e71086607ac7378e6d1ce6011c8c6848926ba18ec3214125812e12dc2658905024a39b42178e6f051a08e2092d19f1ce5044e0d080a282074e5c0a48896814706040cd80a302aa0604092816d031a007405181030016098c4a98275022605e437281b7055642840a9814b06aa0b8c3d287d31216095487f93050fc906361da82ab061e0c9c3e989a50cde0d543ed416d824a00740518103030206dc0b681790dca03c415783d9096a11fc166818c82db066c0c0412585560604051812502da20c40a5835310ed05b60b682af055606041c480f0824b05b415782ab03020e2419980a3080a0f8438382eb0f4a052c092416d85560604005819b0712028c08181b708e60f6423c89530e9a1d6435b85fd07fa06dc14b80a70435028e0c080a302f2044c125801d0dca03c40b6841707ce4bdc34f87a5045a0baa0b6c1810146092c00e86e501e206dc155816d0016060412580a3003a1b94078819b0386098e0bc834b0a521e9418741c383020cf40bc80a30496007437280f10556066c089800b013e371c3a6875905c61e94909866f0fa604142a78545133e376c0e184fb0686098a171c74d0eb2195c7e588608497028c0898181036e002c155819b071203c41258297014e0bb4111821b1b8e1d34418875906a60d5443b8d1712b21772125c18101460aac1c480f1066606dc0b683e10e0e0bac3d289a50fa60c84092416d82f211e4383821b0f4a484c33787d3020a153c2a2899f0a4a13ec216411382f206040db800b08e6176c26b830d067a25bc0cd826b0a0e371c04f87510f120dec38380ad047e092c05382e309c5028e0c081b7001609d40b682af0d6e1d6c05182af030206dc0bc84b506fa002c13a816d018a1ee419e82ab0e9e201484d88c7085a11349c9847921a2234c04b80e9077a056c03d8707043606ec193863101ae0d4c1aa86f51eae3f148e984eb02250ef619e80d7029e39aa1a1c525068615ac72492f70ad10bb61928507052e0e6212ac1b704aa0414121817900160bb425a847307b21c1c97b821b08fe1f8c22c8421049a031c1de85fd01ae49ec737875b01d2454a1dec0a707f90bb60db8255020a090c0bc800b05560abc07881250696027c6e3874d0eb2098c6ed830f064e19bc2e78a271e0d098e082817907ce0c3c19387d30cde0b541db8a27133e093478c41c389ae376c2ca4125836e0954121817900160aac09283250e0e027c17580ad064e1f4c337824b144e267c0e14255820a05e400582ab094211e413592f7055e162c2ea83e1024b029c09242438036164a11cce731cba3ae4265887c83574c140e541a7964a0acc8ee8b088303002c386417192be2c1a0b2c239046602d2092c18113ce04946a2402796720ac458f400b8332098c0cb817904aa191c005828503ea175400e8243072e069c95a929b24f212e2005c263032e0644323825505560ac41e3800b007214942b380270b560f1404984bf03ba1362049c36b0e9a43043e3865d21460b2a013c0390a4a159c4c7876880170f1c0bc82d110f60b2c049830f04ae0ef40a3859b0cc2002c93c8177097e194c38384c3072e0bb440082791e5a009a049c3c51096002c93c8db30276) (ReplayFast.packedGroup 6 0x20da038c2c325aa08cc01085df0cf20b64067838a80db133401ec03d034501a6432847880cb0ff418d82c11c8e0f82030c4cd0145015e12b82b3043500d62779324801700ec017800b14ea00d40b8806116820ec40ce89df1b8e015c3a64061806a00ec01781710e0e2e7a02bc7591f962cda01dc02f056600d40b88070805f00d40b8802f0566104a017c02f001629d401a8171160e00141558b3916822cfc0ce83b102ae277c5928b37101e0a241f7402f801629d401a817116162d040ce89df0f862cda013c57909a24e5a002c005014606740058027007600bc263887c807700ec00280570146009c36985a100c2002c05940618da60184034806d118a100201dc0a3099a009a002c0a3004e133402b80a30016009c002815900ca2c1c03991dd0076168c46a8f5711c23d5201dc0650556009c00280a3160e4774005931f00ae06741d586d3121a246c03e803b031901f606181b5225d01960138005010201f40b3802f00ae028c0ce82ab02ca257c6cf86d3121a0d6c2d0808b0546182c33480650af6030c233830a80cb0aac02b8027000a01f4051895f0da60f4c040802f033a05946cf839d00160192061c08100fa0f42045c321094d015e0458057001601a4059d11f005d022e01380a3099a015c0a7800480af028c0058027099a015c06b8073000a05647b9844b0a3614ac01c405b9ece141479c40578146009c26682ab107a0fec01c8057000a056403e90af0a55015e0518027099a0fec01c82ab107a00bc0ce800b011621f4982911f1fc21c9c05a87cb135e059403080b300ae016c3f440b3804e115c1fb908905560cfc832810b08e9015e2aa8057274d016e1fb845700da022c02d80d48157130425e85b880e31c2c58b405b854e034a02bc29d0881001601380b301b6185c051800b01ce0aac02b828302a201c40028ead0a0a01cc01c895f0b421002002c0b30146009c155805701ce036c141833f05be055422e815100e2002c18e844301563a940d4805b09ce00140618a811d7e0bdc75e40db81ce2402059c2ab0506036c15580570396028c013819d02a2186c30b8071067e02cc07186770202257c33482dd02e9040658391dd02ea21b473c88e11cf5038e0558e71055639dc34882a304f62c1c32985b081b70aac0e58207014605541ee833f0d261a542d486ef21120f5c355889681670c748ca8e6f26fe241428291dd034a0412055ce6701ce3a22038c3871d05015e02b80a280cb063401d824a80af0aac03b81cb01c603bc0a480650226015a032c0e312be0aac0778027107a3db49598f6e80af01dc0778b0723ba3db47b78f690bd62314855886d256500be00580a30226067401384cd055600bc12d898500ae019453a8071166e277c59f8b0b23aa0b92038c2b3162e1c2c58a40658ca6082c8a340578146002c1558b0701ae194c0e580ab228e09b42c4807d029e054c1f58809113a0402017c00b0146044c0ce8027099a00bc58391dd00e6035c0c682b10b622c6c25489dc805f002c0518113033a257c0178821007629d454491dd047100ee159803b13de0f648ee8254807700ec1f78b5123ba07ca01dc3771c362d644df91dd04e900be051800b02260674013895f099a063459b8b3513be0f4c25d80a10da63c8a013c02701ce015c01781590016421420681f0804f015c01780270076028c089800b0b52053c2068477007214d406f90851ec6141479a402f80ae009c01d80a3055600bc03280711d5a10bc75285ed0c42181475f407183be072a032c0e9004a10dc78691931e25018e18381ca805f0aac0e5802f01de03b468c843303d6396472b86e9051e121c3484057804e00ec1558057039611c41034057804e00ec0058057210a3b4c0768f6880af039c06f8f1c804f018c00580a30226067401d805700e2132c032867d0d0601d405980df004e047c06b895f0076047c8bb811301b63a8c74c815102063a0428d811a8207243485640db885e3ac47598e870cca178c31181a90bfe1fac38d8697255a3ada013c2ab063a0bbc1518e771cda399c13d8026816701d41558297063a0bbc15180731ca101d607480e3004a02cc1778ecc80cb015c03280e9004a3c3a032c05700ca01d406b80731ce501d618e80db0556061c03a40db860e1844761406580ca02cc7574065885e0192059c0e9004a10dc78540659d4e03a47874063801642140ac80a3022606740318075251e1824309902e80c7028c265800b210a044c0ce803b00ae01c48ee80630cf21a0c03281c300e607f476940658d06421499c80db120e01cc059406381464774005908502b20aac136933901b6061c0398153016609b428f838f04de0d8c2e6405780ae421403240578996040c0b880630afa015c3d54103834e132c155802f0dfe09b424b85f3236219e43418fc30c820024003930508d616cc2778817020600e421181c300e605b473285051cdd070e429835110ad0196155873922be019403a826d034f132c401407585562c1c15184cb02c60162038c2e3007601c403a811f823e038c0e1407580ea01c408980a3251e1824309888d029e124401c407580e20b8c05185790076044c0ce800b03d2069c0b8895f03f201cc03a90e509aa00e40e1814f0b0e07f60c682b1163602844ee41c3823e10dc0748ece80eb052c0a980750386047a0f4c4cb0145))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2bc8585005a068a02ecdb3005615142a380490282145c01681a30afa0a3498d815b066a05d2016c8a9028d00ae0bc85790a8e05042a28519073e16d42bd832f0f0600b41ee88e10a2e26cc015805d00ca40340d64065865e26cc0cc82d306a20eec18f89231c3e02ec100405d82820cbc169900d035a1af41a88211124500b60bc81410add00ae2bf817880274a9c009805f005a00ac05581790302068c07292b50482030403285750142211c0ec84a0805b01f40d192b5002649e4892802d00be00ac2b280ab106e0394022824100ba019203ec013011619bc35f4013830205e402f802d06ee4a9c04980cf01ca12f4064879f079e004c6d980bf0e3a111c03e40c980be00b40bc92a70126060406780e5096e032425e874f2136039c21687150c560052073c74f030205e4016805f0a72371c3d388590a39032625a83370192486c3a5879f0cba1afc0f140e580be00b40bc8181019e039425a8337013e03243a1921a81cb060402f802d06ee03941e783a10bfa08f41a388590a85039602f802d02f20604067879d0f3e1e8c3ac874f0e824a5c84d80e5085a1c5442c847881cb0604016805f013e14e407a92e50bb5033e14c8459019e09f2049c1a301263b1436581ec8127232c76286cb04e20bcc223402d80be00b49538285034636cc29383bf0b5602fc049807d097e120426c402da3861a0433f867b0cce19741df92a710f636cc29382cb0b2e05e4168805f10be05dc42c84bf01ca1c047629063012e00b2072c859098621ec1658db3030209c43648403012e00b43cc871d08aa12f202fc0e70a9a040c2d580e7020216b495a810b07b2017c072870500fa196489280450649042e08982ad020216b408582e11b6614a407383c70192046c0ff850682370dd405c411382160b8407383c71a42141c1d189908217039c2a6410381ce068a080c309003a1acc073c1970202039c13141018202065c283410181ce16b415683a702f20db4166815f003a1b640db83d925f21d6c6f382e081cf038c0cb85bf036e1c1c1cc80e7014e0c92073c50705c2031c1ec82c7055a035c157832506623d0a071c2c70711036e32e93a681ab027c1f440d3886e083a067d21b0a721e7a061c76f244902ce25f84bb0595022e01084ce80e320bc05d82050146065c08c88ce80db02ac77c402b80da01840bc802b00e209f2015c06100da028c1b5874f0f3e05e4168802b09760b2c55c82d51c920a641d083ce8057068c036806101460dac3a7879f02f20b442ba80a103b2030403882cb15720b54724802a80e3020c1b587530f8215d4050861f004221341f683dc80db12fc03682b300c901b625f806102f201b472482b5074212cc1bb83cf0f3e14e4032406d897e01ae38a801c80c300a411a802900c20c6c192805d81460172015c02b079d01860bc80610d3a12ec2c882ca80c30184035806d09760b02036c01d097e0dbc2e48065068e21642b6406b849212ec38a84be80cb185425f4029858e00a400e838907c100a616380210dca028c0db8179017620bc0148efd0d2a17bc77f406184fa12ec259402982f2028c3728d5b14763bf2010c029099a06dc1638021099201841c4823a80c300a426681b700c21324010819b032e20bc25b81b101ea1cfc3df806480531334384802880bb05e441a82d10142231c3a9874f0e821e7c07a83cf01821c441d1839d00ba19bc690885708e501761d2821b04660ae432f4029899a1324010877b099a05e401084c900520c6c41a83fc807b10ec41a84be805313340108061099200a2015c80b256a0eba014c17905a212dc123831b082e08d419288c70aea1d340ec875901821c440e7823305724ad432f4021899a1324010805d00521b9400e882f0176187c19a8f02805300a401084cd099201ac01e802a80d7133402e80291075017601484cd0e1100f6379823d24361e7c3d187770e8200f43fb86e0807b1724234831680530b1c014882900c20b1c01084c901761334417861f1df500a616380210c3e018426684c9005202ec4178efa805300a4266801d0dca0b1c010861f00c213240c9803d0f4a19bc3e990ff20b60a8201ec0d702323d2a014c4c9099a187c163830f03260b6c0bc89590cae00744218861045a031c0148fca804313340db80208053079c11840218586132414584cd00420074372805d00da020c2668021003a1b943b484cd00c20b0c01e80710182008400e861f099212dc2788229005201aa038c083099a008400e86e50586187c038803d011608a4278876880e301742668021003a1b9416184c9051601b61ef876880bb0084161861f099a13241ca806d010601c4266801d0dca01840d1805d011705443db876880e30e541aa801d0dca0b0c1308267120a0894346860f2172242c3b4406d8182133403083950042007426484b700d71b9438288470dc212fa010c2c30c3e1324266806b072a0e5c010803d011601b402281c5019e0a6c983822480db13340358397007a02cc045406b8586187c26484cd00da01c4035808b019e01f497880c302f21fcc0fc40c380da022c30f82c3099201c403580c3019f17042e181c50fde19d2061c06d01161334059c07d0ed1022e161861f099a022a035c4c900da01c4161861f099a01ac045c68d017e19443b4406ba4f2438c161867904f20cd4035407d8cce) (ReplayFast.packedGroup 6 0x23cc28d93a10d8a026406588710d06050a065c5a11a8202640a0815911e6146c36686c5274206742d0856f0b6e06646d980b7035e014c8ee8f2d06a60d4405d83230196351484280cd1e0502660a085a102b223cc28b855b0ab2155c28d86cd0d8a4e840d0819d0ade16dc0a981991b6642ac47080350d72170c2f882d3069e132c1a8838f035a02ec0658d45210a002c2918747019a3b4c019809906722b2a066c88300663d52065c6752242058434640b78726014a058c153021102960008199110502668068f15095a3c9a019c0bb011600cc00080c7013201640528a370e1e297a052c001006602945ca870f1779029625b8001006601dc0738575011600849c3874d0ea61d643a080f90556002c15988490546488c6558c5b041a46b46ed8129007201fc2d091cb194610240658f0e813b1c3c64b40998fb22eac04f8a4c807b21bc50c40338342004e00084b701164e4c0bc80a3036e004c01980a90436031c83b803c808b027c0064033896e0004045939302f21c1c009c1b701460c5c1118479018e08743ba400d82e2017a000c00112be05e4006801d0dca0084019808b0b0219bc0bf84b70162017c0d182bf036e3e5c3d283e50a9e04140098355132a0c9a009c95f0146007412e80c120ee116425a812d08fd0036000895f011619bc0bf81790162004c15f883106aa289c11b400180020674010800d03da00340bf80010996008425b8db3008a02245f788b5192e28dc050857513722e548ee8ca90a761d343a987590e821f0449b80f30a7a009423e408980e202245088be3253a1d3c38a879f182a1c948ee8b70811303141588917145a02243ec91dd0abd022615880c501ea1cb438a849314ba47741ec407198de29346038377018a0ac4232822f0bf62eaa022c0011b66132c02292970eb21e7403880890ce61852044cbe10e4a1852038c0450e2a00042d180c7096e118c3dd86c70d824a5c3af872b0b3a12c432e90c106a2014c3ad874f253a1d041d18a17056211a41f483d9012e27b4161809880a715f40de4045800236cc00684cb008a014c5f68a0b17ba2fdc1d4811d101e2f42029c0c70b3a003400084cb096e0eb40298c9f23ba041c02a83e880a73cf43af872b0eb61efc063859d001a00042d184cb004212dc23183e311b612bc32e86c721820d44038857d00a501c62318a3f011215d429b843108f90116063859d000236cc00685a30996008425b86e5008a282c51a8f3d08c615cc2eb83e30eb61d7c1ec865d0f7e1cac03890c1095e026404b842f08f9011637280011b66003426583850aee01145f681d117b90116063859d000236cc006817f01ae168c26583ad1e7a030c70d875b17261d3c0b9809700e2026425190c10d8e1b0433e866700f23d54022887f067d02662d1835106ba045c13486410cf20f5437e407182fe0b0c0c640538aca026a006c1a10003028c0bc80b100020084019817f096e017c3d781b700e20b1c43c80d7014a16047a28d7520ee120c22c896b001a0ff4126833d076e3d1a000c021006605fc1f68001036e02dc0d14001804200cc25b808b08da029436c887907da13840af80a3016e017c1c1857720ee05e43cc84590bfa12d4867809d01320eb479e87b30eb6014c40280010f620fd42f181ba816f363412140a590f2008401984b7003a21646d984790baa148428482af075a029406a805e810f07d42ea405782ee065c02b80870e1e08d2043c0570ed2021c2c181f90f5207bc38780cd075e0a1421d822f0322017c04f815d06f6028c36d816b0efe1d3c3bb92f904a202da0b5c43b045e028c23740578ed2021c2c181f90f52095c10d80570322017c17580cd075e3cc4274849c824b1e2c07f40fd858a0e22043c197005305e400d8049061e05e4024805f0146006c01481ef010e159c12b828521364b1c3a6834d0efa11ba043c01b02f20124014805f0e1e1e6a014c70d00360334175870f02d61c3200dc1930066008400d86e5030e065416381790486028c02f86b9034e402c909866f107a15142a886910d2618c430f80ad0052025c075849b010e3a5a019c1870a15006e019801d00360d1407180128037007400d803301fa130a019c1a9003a006c0c380330a821494082403d8336017a019c3bf0fc6061c0ca81790aca07dc35f866f01ae04640d88125036a193c32481af0cf609c4380854f0066210431681cb0712020c01e41b58d2a47b41628012824b108409241b18cfe19dc8f68389002506a600e8021011606a49c985d9002506a60c38541098a041200dc01d030e0f24009801b0071061e0c38db30039061e0bc86e5030e169c90982c70d7206540d3c0d7014604647a641879b6602c40c34177832e05dc0094195832e064e0bc8049002600740c3c71510b905de0ca817903260122083c45f020d05c60ce816d82f202c20b3c5fb193d05960128f0c82af40540128e9c8217042c820401780321c1c00b4149802e1c5445a4147828e3aac2178eb4828f10dc012903a8237046c75284372065046e012842f1d59044e39a91c48217009475e4103804a39d2080c5e51725039e23d8c9680fb266427685c100fa004486b40e5993215c451a40cf8e1e2c12064cec1086e412a055cec1004a410a049c0931d6210bc7544093804a10dc81b407d8b86100c235406586ee0dd41ec405d80ba)) (q (ReplayFast.packedGroup 6 0x3c46ad8a3b0152103c9828161002605ae0a48f7082c303c46ad86d101e5023e0ac815101de03ac1ee85f302fa03c4036817101160cfc04781db00f202ec1cd8629021a0c4c07940ef82b203bc02483dd0116028c9a040ef81e205440ac808b0bd21a1433b804901e6028c40d90ab002d03b6045934481d710648ad40e981d603b479080e91d7903b607780ed1cc103ae77e900b01d63a5a0aec04b1d0904ee04584ee805b4c8c816400d805a0032052c0a500190226044800c827342a4006412f8b4a0032094d3a10019049631a800c82470f4c006411f88ee003208cc12f0019045e872800c822318ec0064027804e0032085c183001900c6018800c821314c40064107834a0032082c897001903fe3e5800c81fb16a400640f987b6003207ac817001903ce1fd800c81e3097c00640e3903a003206ac5c70019033615d800c819743b400640bf91aa003205bc64b001902ce4af800c8163096c00640af930a0032056c55d0019016602c800c81534e5c00640a7a2d60032051cd410019027e8ee800c813344ac00640918e060032045c5a10019021e2bc800c80df168c006406d83420032035c199001901a6265800c80c316dc006405f8b6a003202ec57d0019015e2bd800c8093084c00640458c0e0ba2014c70715a5007626093548037116c0844013878619c2006c0290036004c006401b803a015c02e8707047d003600d8045001a392400d801d00d61b8a006c0a3003601ac006804500520b1425e800b062218cc800401d8036015c022804900520b142de930502da44fc05180a710620d5411b882f01160184036401b808a05e401482c5003a1b9402f801b0cde0f947cb899f0a9e15140bc8029058a028c4ca8ff480bf05c4187400d80d2017c0064069803a01ac18b405f8092116404f802900ae0a040098045058a1c1c05680a90c62276202bc19700510116014819700d2017402b80a3009211cc06b811905021744280817900ba1b9401482c51e9a1ae402484730336011402f8799061a077425e405d803a0c24035805c80af021c2ed86e500ae0072034c0a302fe035c01482c5002621e47a4806f003a1b94024817901e201a400d8099096a11fc22c86b724120dfc16684bb097a1d6c29780910899026601480690772007411782870e9a371c0064069875a007437286d902be01240bc82cf12b201a4421886b126d01be0bf80d700520b1443c80a306663d0a035c0fd005101260db802982f201240d1804900ae01ac187801d0dca1b642c6809905a2017c0c080291346021c43d82cb074e01bc05784bf0166211a057c2c3017e199c762860b078a16ac37281dd031e02c487f80ae80d701ac09c40afa27a02ba058c13b239502be288871d200e093401c4099809208d40d1806b80ae01aa037c01d0aee12942c6828500de10ea02ec26b00ae162a029c4bd0fa1010e2b592e311a500b626e847680570f043ff40178132042a005c00b00a613540158043099e218c0168503002e1cda021cdb30056014c0a085a110664e840c48827034240348dc80b7100e0d9487683911a8240344138189231a032a005c5030056010c00581530b4235042d2814102b223cc02984fe808705c402b81a301c6005e009852d04d5002e00b802b0b6a06840b880530282002c021833500ba02bc86e84cb0406051a057cdb3015e435c366899d23c605d2057cdb302121234057405d86324a42021c5a10282056c021805d08ee04242ab855902490176806884f21ad010e0a0815b0b42066401590dd08ee155c2ac80ff1a821a243c58043260a047c0fd400b802e00ac2da81a10b42014c40f8141065e0da44d9811121ae35040b484770a364d8c2ab81090cfa1a2434181d703f60c2c0e688450015005e0cc81711b66014c0a0805d02aa4c6c24a872301ae005c7ab405d834236cc0158053103e05040ad833500ba1a0c057d0ed02e901762d0800700ba0684084841f0b1e05d202ecd41081100ae0a080af016216840ce821307f618d42db86cd237215ec01590d700ba001c98d83db07b902c605780570e1902be0298141034202bc19983b3058e028c86c8e972016403421a9006815f0ccc47982c70146401c219900a813310fc0f58eaa80a7014c02b8099065e0ccc09c409980a6026401482c502f20e2435c409980a6015c0a08099201a146c8e586c50d9a151405781bd071a3f7a04cc053028224f419486c50d9a02648e58545037a02be0a091cb0a8a1b1426a8179062a139405884f88133050419486cd0d8a0d9449e805300ae23cc0ad812109ea13cc04c86dd049e1cd204cc4e5261e0f74113830d00261b9a029cdb30282168404c80af22c2472c0d086c50d9a403486b8007016e056c090893d00a64c3c27280cb844e05d205bc4d50b4205048b08579065e26540aa827f025d02be04c8141016e0cbc19a8f2d2462455c057851b01c20422057c6b90afa48c479685a1201a032c28c899d09b602bc85340cba1ae00442be86dd0b42026c1ab87351a8211aa05bc0991b6605040ad819d03423f3c05b810907ba40342da83290d9a435c98d82f905f6048c113835f06c21cd41278174816f032c05b86830c6902de806828d0c0e0ca498d86c5016e2382065c5a1019640341468329263642a447040cb8bd6146c28b86c511c2151c0a140998b4205042b785b702b2) (q (ReplayFast.packedGroup 6 0x10dc78b4085809e03240358093233e397c03490bb0d124c1474a80df1ce9013e02783ed0156181c183804f020602140488689004a397c06f8e9481230a340488171120902460278069010b07ac0128eba8103001c00891ed0cb202d203dc091214d013e05280850102030406c804f087e414c03d81b881b303040528085009e190c146800726ba044424180488183029403480c1010102960428081009e01e48218607051a0c1c0528f60818310fc81f40a582e2241406e8f1080f32064045807901f2002400390d70262170420384ef01e9021671e8e1d0bda0caa040cea91d8217b430380810526102a040c0570bda34fc0278643051a022c00381330222120c030407f8bee003c2058009000e2064098813a80fb18448e2807921ae001c07c407b80ae120c089407980fa3ba2033c339087232a2031c70f15e1014e7fe80251d2501060b887d8807f080c2038553081217041498206806f01b401c4033877604d40d68126804701e40d9848a801b053c0068023006604a4228815902a600dc01f8433025e01a4814403f829e00340118033007d00de0a7800d004600cc094804102b200dc01fc44f024900de8359024806701040338445010900b62ce8052804f004c345402382b2008c01680272372407a013c023081a00b40f5802302b240a46ff8e0100be009c39a902e805b008c006814f02b2054c281844b010211240098033005a3e12019c1590046112c80b402d89ce00dc21587d5214a1d141f985e10bce178c7d280331fa5008e011802d00421152019c10f05be0752016c14f0046047c2a3808b08a60182011c14f023e151c006815902e201ac036808b0016008c03080a30d1203ec08f85470116146c03086050802188400085eb122629d47fa402382b2405c2179022803b022c030400d820e0074041800b00f601fc0a7808b005a187430c86830cfa435c00684010046075c45f402d8066007402f8153010601fc07c8117001601ec0a7815902e200b404f80bb1e06029401f90d7246240b201fc09f0116146c20092750c261bb4343803e804f155c013402d82a6020c03f80f9006601ec0ac8117005a405c35c843c8067054c041807f01f2045c0a7815902e200cc060813901de2324031402d805a435a060c033003a054c041807f001601ec0a7815902e21a0c34380d900c702ec3ec8f02806b137c2b5403380f601fc00e81530106002c0a7815902e201ac0368077006a1a0c343811b01b204040198001023a018c564403380662b9c3878ac8806712dc03b83a90066030407382450b3a03dc02a40339eaa00cc06380c5180d0366326825903820e3c06c8e3305fa1264351411b896e2afc6378001018e31d43ca8f550692440406c40ef842e0c0c4708a2a806b04e40778035159103be09c80638e2a2b9401ac0010055007604180ee802f00d43038049002e0a4c9ae4017823600d430380170c420cec0788049002605c404580630cfe0b0c1088061014615240bd81570c5e22fc015801d09821f640b2415789fa49240a588e101e5018e08d80350c0e005c310800b0026018c4498e1f04661ff2031c11b006a181c00b86210656004c0b8808b02ae071c03180bb016a235c0864063806a181c08d806282af0cec110411b881a00d200bc01702b2054c88a40178bd617b400b403582ae00d488a8151024900d60ab80490026022c078803500c203f409285490a2a054447083d50602221a01ac0f102ae046c0f08049011605a40b086050c6e10040a8814f027e057401a4161811605820b4c0f103c2022c30b840102fa05440a7813f08ae05740b0c0fd0a290576045850f11c20c0c7c3810d21e5055e0a5812482370504092410d80ae05a484540e983ca1ef43e287590eae0d02013c08b23721052009c0f1004e054c086801301d2045c0a780f302361a14816410d804e053c086840d02490436013810d0106053c078806d01e618940ab83d502e9055e0138013021a020c036864d02ae02cc5838ff082af03c40368027021a020c0ba411b8be242aa08bc4d5022d043601380ef829e022c478806081d3009c04580410be6026604c8060804f009c2f9806b011603a434280a300920582001c229000608aa074c207004e17cc009806b00da022c0248061014605748448f87081e056c98281410852081c047808b01e2072c33d86fd02e9023e113822b057a1ff201ac15703d610fc74c402781160f7405180490cee1a142f480f1002601b40b880270c8222fc01580350016191426080050236186404740a98d72005a047d17b201a435c0ad8e1f263500d6078806d07ba19dc2f481710026009c32088bf0c3e05d2013c08b07ba028c34280bb05cd004e0368171011605640aa815101e203bc07580130bd21a1430f80bf01fe03cc855802703b602ec074402781e6022c07f881f1ab61a8419f838f060a0994074401382b2054407780eb01160f7410385f3083605f40098145033e23041b9401382b2054407780eb07ba17cc0be820701e20554035806d02e2022c009833b065e0c7401380bb1ab6196c6b3810d07ae189c314803501524cfc207930505520b2431240278116076c1c784db01da0b5c28c92b301521baa009c15907ba17cc077815101d603c40aa806b00da022c04783350026076c16184db0a32009c0b0d0890356103a009c3dd0be6) (ReplayFast.packedGroup 6 0x2405d804909aa0014005808b00b2005c00d9161031605447814009810e012426a8005003a200c005808b04ee002408280f50296170428b91610412435c03e890506ae259a004c08b09aa021c13b804910063f3c2fb81190fae00244b3835706b202f403f812b0e5e0422012c005003a3f3c26a800b0116009400d820902a20d9a012c7a9003a0014006806d1006002c045916104e6062c0a8808f02e9006e7e7811900124acc2e5860508d6358c2774017801a01b426a8087000a0074401800b0116041407a91b3052a052c0aa85c50b821a3428b9161011e1b4405982c880274d047ea8803092e1dac008d0c30d0200fa002c0130556010400e804501160044006801b201a009400b805d00d605c4036809f00d2012c00580050452054419d802700aa0164346864900e6195482c402790420acc38785e507b22ef45c3880f153d004e020801d008a0044006801b201a005c02e806b02e201b404f8069096e012c005801300a61bb485381390d0248c41a88355060e0aa41d58035004e02240e4802c804f009c02a88b50ee90106008800d00ba01ac0b8806d013e005c034804b016600045458063002601ea008c0450022003400d401180220aac02580410d724c8c022801d001640343fa806d00a20012008c04b00824c8c022801700d20074006805f0036009402990d70d02004409f804d0dbe03b445d80470d69013602580410d7200749918045001a006c86b813f00da002c04587b50a32136c35a85f902ea0cec0474041801a007402280170082014c1638069004a006c005806b00be4164411816f0c221cd486b801108d6174c36880b302d5010600e8045001a006c012801700d2002c026804100be013c039c16f0c221cd486b80112441013e0229058809b18c4155801d008a003400d8025002e01a402f868d079a1fb400885130e6a4162022c00d002e1a0c025808b008a017c02688710dda050c34d86990a290136022804b011601342f588e111361ad2026c01d028e011600e801702e201a486e89050c0e1a24341806d00d6013409c813d00d24374482867d0d120114177804f1516000486e890505de00ac03387d9018e01d4728404f80d201cc0008883009d01ce01587d9009f0524764404d802e017c036801d02e201a486e8905002219f4344804522f60bbc341804f0096002c045931b02b60cfc10a861d04da0cac02686ed0286429c796869b06ae46d2026c06b00da05c435c821f02020f640a480a11dad005e025801d01e20134006806d002e02a2026c00d07b9012e08b8121010e135427b801d0016022c025818b0bde1a6430286390da1012e04384d509ee045c00e800b01160134025800d0dba18e40128561029623ec913404d822e04a40a6801a8097045c090808709aa13dc4d8801d0016022c3fa90d7004a0f74008813f117201a4104913d008f1fe439a4013803a004c9a086830d0e014a019cca9147e2b4c29b8c9e804f2b54655935b00590076013815100420494208801d0a9203cc04580a300da012400680eb00d6004c0b88123009a012c03980b301da035c45a8047011a186c30f8032811b0084046407380ce00ac063859d0976118c25787c90f9a1d3c3b182e505ea0cbc459404b809a009c0a88021024a104404580a3024601b402583a30166019c0158fcb018e167425d846321910136010801d0ac6152404580a300da009c0a8800d00d6004c0b88123009a012c05980718e2a033a026c02101d6048c5698acb13962b241c288c701421d4c3e0884d07da1c1c1ee8ad50c36187c0768033008d012e006802702a201b40108155009201ac009804b00420494079804d004200742a4808b014615ac06b80f1029201c4039808d87ba024c7b84073804203c430d861f11c200cc033802b09763db2038c0210d2a3cbc22188e109ce3ffa026c2ab01aa4c7a025c06b004e0544036802101e2004c0b8808b0292028c092841100960aac06a81751b660012025c3a300964a5c2ce875f0eb21cac3ce83cf06f212ec44a404b8746157c03383771b660f3c3578070808f008434a86910c360452013c02100da009c30f800d00d603c400981750c3e186c01080b3003a035c2a48283006702cc33f82c91bf622fa013c00d004203c40098171040e0f74013815b028200cc039804b07fe01340478047205a1ae48aa808d02c63c0a039c02107ba17dc816404b8116008404c403380420034103850d22b60f74045814507f204dc0be810c804f008407e808b0146052c0458519001a00841ee80490096456c20785c300e636cc01980270cea0a4401080130d29009e0108026806736cc0098171006622ba039c00d00420f740248f87040e01ac486808f0166035c0398f54812717dc01088c501c21a64855856501e21b3a042c20707ba109c036817120b24e0c29f80470c1a4c8c066809f014a3caa031c0691106016201cc06d00c600e40358aca80c700e437b806b00c500e60b8806d00721c3c51b403980da02740b8808500da130409180390aea130404f859f0e1e1bc45ca874d01861d645f78ddb0123316c7248b36810b01b437b8066804b34e40128e16809f021421b8085009e010421f9048810b01040278eb108663aea020c04f0192013c049804f010a02448cf806d00d2200c34480d304da010408040a584321c3c02a4091a33e)))) (q (q (ReplayFast.packedGroup 5 0x27c014400780ae0014036800f02e200840af8599000e29046558b9f1f96027c329875b197e234c04b91df093e32cc23083f0800f01b40b8800707b2027c3f34007800e025c4698009001e0014036809f0c9e00540e94009801e1664002802100da32a45ce8fcb04a61d845fb88150572036c37c4007800a008403680af0e0e03fc3008b9c80070014010801101c6027c00b80090106187c00582bd07ba00c4001800724ad00260028011013e005c387802101c61544035817100020034982913f015e086400c8727003a186c00485d300463c1c8398f08804705643c280d1016d006604f800500d64c140b8913f0042185c7818159118a3caa006c0050022027c00b870f0042038c2a880fd00da05c400c801d0cda1a2c32780bb04320254781815902aa05441ee8207001a14cc20e8184803b0014008809f002e1c3c01080e30aa2003c00091c920ae00742dd85f700121a9c9a9840f0d1602bc04090eb040e05640a7852a803b0014010800120ae472404f81710196218c9a980bb043202dc7814019800a01b4008809f0076005c387802101c6154402e80010c36185c00485d300320074369907301360eec06583550cee1a14152401d800a008407185510c36185c004801d0ba603447c6835305e10076035800f0a4a15ac0638cf680330174007800100321a1433f80cb214e41cc1a883550552109400dc05b02a23d6200cc01b1e99005e387806b00da000415b801901ae005c1648f4d1e96006e8398f4e802f01ac00780d70032001403682b70f9e05c4032861f1eaa0cec1e7879d0f3e1d64717803d153e2abc29c8aba80231c3c0b888a3001e005c00d8715002202e46144011800a187c010808307ba002c00780171c920af4008833b0005006e38a8b68802f01ac0384013800a0084041861f00160cd400183dc8023321c97b8c54801f000401b400d800a00841ee8001010a024c794400b800a00840419162801306bc01140078796359a002c06d03da000604580a302e2001400e8009001a02cc009800100da005a000c005003a00240078203001a154c03584090166001c005905922624d040098fd51006089400886fb0d1600044418f28802f102400393410406154c58382c903f61fb4346400d800a0074004800f0406002c203890d20b1002600e800b0092002425b806d001a009c00b8025014a006a012c0bb0dba019c0158463018e167417287d90ebe34643958437095d005e013801d001202ec024806b000a018c441801700363f3c012854a804f0024024806b000a0074401808b0dbe18e4000806310b6430400b88bb00f20d6c1a883150252054417f401b803a) (ReplayFast.packedGroup 4 0x94c3ad8bed0e9e489407287a9186204b462c8e491669004e006800500da05c401080010142004c06380391952005604f80bb1e463c848398f1c802723ac008c75b0ebe1d3c3df872b0aea003c050859900d6001403681710042004465480330976118c4268077129612ba008c8c706e201b40b8805d013e429c378863101d100360078599000a01b40b8935b194232fc2ba809f19562e7c2fa80c709761d4c0df87dd0c3e00ba005c59902be05c4372870726b63284469874d0eae1d643e38067018e12ec231801f10490026002806d02e2000c5208007146a00840008707147e027c51b8055017612ec4288f23055600bc00986d2800f00140368007000600241d88a250752318c7248b40801301ac0368ad500520014036800f00d60022003c00300d60014036800f000e2b543838ad30013027c32780150a4a2b32003c0070e9a1d64001806b001e00140368e2f1f96376c04888b4800f000c002806d001e05c40038241001229043838a3f0c9e00542928a388013000c0048241000a00840368dc7070234a40058cb11132028a005c003000a01b400781710042000407180af0c9e218c79d80a711324dfc91885bb0ef2328c85780c700350026035800500da05c401089cb1b8e0e046948ad3159a2264071400780d601b40038ad51522)) (q (ReplayFast.packedGroup 3 0x1842b180ad016602c437b800f00da0ddc0048c0b1c36042a004c599126e030c3ad874f253a059c2f24007801e166400180050002008405680b3016201b40b88bf7147e327c0628011126d000e00080030e2a003c2cc815f0db2001403780bf016602c40368171000e28d45058a39126e134c3b18c2f146d001e007800500de02fc059806b00da001c050852500862fc2003c00500de02fc058800f00da25ca001c00f00d600040378005017e14942b5400180da01ac001800915aa001c56481710b5e2b2c25d8029000a05c40108001002900260038003000a01b400781710012002c0068013193e027c64b8b9305ea) (q (ReplayFast.packedGroup 1 0x275c5568ae515a60ac4050897b0ea61d0431f8aee800f003c0018005000201bc05f8021015a05c4003852514c9001e00383a30006000403780050042) (ReplayFast.packedGroup 0 0x35800500da05c40108001016202cc0568003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33773 : (runProg 6 (evenMask 217) (s33773,get4 s33773 0) p33773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7652,(R u1 Z5 1)⟩,⟨Z1019,Z5096,Z1019,Z1019⟩,⟨Z1754,Z5546,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R Z6512 u28 28) u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4247,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1167,(R Z5201 u20 20),Z1167,Z1167⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨(R u120 Z2876 120),Z6769,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1356,Z5305,Z1356,Z1356⟩,⟨(R Z2188 u108 108),(R Z5831 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3260 u128 128),(R Z6984 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4618,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3540,(R Z7238 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R Z7697 u28 28),(R u65 Z32 65)⟩,⟨Z1036,Z5121,Z1036,Z1036⟩,⟨(R Z1812 u103 103),Z5575,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2678 u124 124),Z6572,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4294 u20 20),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1196,Z5224,Z1196,Z1196⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z6836 u28 28) u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4519,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1406,(R Z5335 u20 20),Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z5966,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z7013 u58 58),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4666,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6244,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3616,(R Z7364 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R Z7745 u58 58),(R u65 Z65 65)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨Z1845,(R Z5617 u103 103),Z1845,Z1845⟩,⟨(R u120 Z2764 120),(R Z6660 u52 52),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨Z1238,(R Z5250 u103 103),Z1238,Z1238⟩,⟨(R u8 Z2043 8),(R Z5753 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3037,(R Z6869 u52 52),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z548 76),Z4547,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1468 29),(R Z5372 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6014,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,(R Z7104 u58 58),Z3395,Z3395⟩⟩,⟨⟨Z920,Z4731,Z920,Z920⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,Z7522,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z5172,Z1138,Z1138⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨Z2807,(R Z6728 u58 58),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z357 8),Z4384,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1315,Z5278,Z1315,Z1315⟩,⟨Z2136,(R Z5794 u103 103),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6924,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4582,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5406 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7132,Z3465,Z3465⟩⟩,⟨⟨Z962,(R Z5078 u20 20),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5523,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6464,Z2522,Z2522⟩,⟨Z3756,(R Z7580 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7658 u59 59),(R u65 Z20 65)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨Z1760,Z5554,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R (R Z6527 u28 28) u59 59),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z218,(R Z4256 u20 20),Z218,Z218⟩,⟨Z1173,(R Z5207 u20 20),Z1173,Z1173⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨(R u120 Z2885 120),Z6810,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z478,Z4467,Z478,Z478⟩,⟨Z1360,(R Z5314 u20 20),Z1360,Z1360⟩,⟨(R Z2215 u59 59),Z5845,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u64 Z3267 64),(R (R Z6990 u28 28) u59 59),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z750,(R Z4626 u103 103),Z750,Z750⟩,⟨(R u93 Z1528 93),Z5444,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6140,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3566,Z7312,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R (R Z7706 u28 28) u52 52),(R u1 Z37 1)⟩,⟨Z1040,Z5128,Z1040,Z1040⟩,⟨(R Z1817 u103 103),Z5586,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,(R Z4308 u20 20),Z282,Z282⟩,⟨Z1200,Z5229,Z1200,Z1200⟩,⟨Z1984,(R Z5730 u103 103),Z1984,Z1984⟩,⟨Z2979,Z6843,Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4524 u103 103),Z512,Z512⟩,⟨Z1410,(R Z5347 u20 20),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5986 u28 28),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3333,(R (R Z7024 u52 52) u58 58),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4674,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5472,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6280,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,(R (R Z7395 u58 58) u59 59),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4172,Z7771,(R u65 Z69 65)⟩,⟨Z1107,Z5155,Z1107,Z1107⟩,⟨Z1851,(R Z5626 u103 103),Z1851,Z1851⟩,⟨(R u120 Z2771 120),(R Z6678 u58 58),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4347,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1248 u72 72),Z5259,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u120 Z2068 120),(R Z5762 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3043,Z6889,Z3043,Z3043⟩⟩,⟨⟨Z564,Z4552,Z564,Z564⟩,⟨(R u29 Z1474 29),(R Z5380 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨Z926,Z5060,Z926,Z926⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6428 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3682,(R Z7540 u52 52),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4212,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,Z5178,Z1142,Z1142⟩,⟨(R u109 Z1917 109),Z5667,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2817 120),Z6736,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4391 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1335,(R Z5285 u103 103),Z1335,Z1335⟩,⟨(R Z2161 u58 58),Z5802,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3202,Z6951,Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4587,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5417 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R Z7146 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z970,(R Z5082 u20 20),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3773,(R Z7625 u59 59),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7682 u58 58),(R u65 Z24 65)⟩,⟨Z1028,(R Z5107 u103 103),Z1028,Z1028⟩,⟨Z1765,(R Z5560 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨Z1966,Z5712,Z1966,Z1966⟩,⟨(R (R u120 Z2890 120) u128 128),Z6821,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z488 76),Z4494,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1388,(R (R Z5319 u20 20) u103 103),Z1388,Z1388⟩,⟨Z2232,Z5856,Z2232,Z2232⟩,⟨(R u64 Z3274 64),Z6996,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4632 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1532 93),Z5454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),Z6156,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3575,(R Z7332 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4150,(R (R Z7725 u28 28) u59 59),(R u1 Z41 1)⟩,⟨(R u29 Z1050 29),Z5136,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨Z2734,(R Z6608 u52 52),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4316,Z292,Z292⟩,⟨(R u8 Z1209 8),Z5236,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2001,Z5736,Z2001,Z2001⟩,⟨Z2991,Z6851,Z2991,Z2991⟩⟩,⟨⟨(R Z534 u12 12),Z4530,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1444,(R Z5358 u20 20),Z1444,Z1444⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5994,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4687,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6370,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3641,Z7504,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4187,(R (R Z7794 u58 58) u59 59),Z88⟩,⟨Z1116,Z5159,Z1116,Z1116⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R u120 Z2775 120),Z6713,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4362,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1267 29),Z5263,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R Z3047 u124 124),Z6893,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4559 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1484 93),(R Z5389 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R Z7119 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z931,Z5066,Z931,Z931⟩,⟨(R u80 Z1638 80),Z5510,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),(R Z6449 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3715,(R Z7544 u59 59),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z5186,Z1146,Z1146⟩,⟨Z1936,Z5674,Z1936,Z1936⟩,⟨Z2828,Z6740,Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4403,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1346,(R Z5291 u103 103),Z1346,Z1346⟩,⟨Z2180,Z5810,Z2180,Z2180⟩,⟨(R Z3207 u128 128),(R Z6965 u52 52),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4595,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z5423 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3505,(R (R Z7160 u52 52) u58 58),Z3505,Z3505⟩⟩,⟨⟨Z981,Z5088,Z981,Z981⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6483 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3816,(R (R Z7637 u28 28) u52 52),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R Z7692 u28 28),(R u65 Z28 65)⟩,⟨Z1032,Z5114,Z1032,Z1032⟩,⟨Z1799,Z5566,Z1799,Z1799⟩,⟨(R u120 Z2661 120),(R Z6548 u52 52),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4278 u20 20),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1191,Z5216,Z1191,Z1191⟩,⟨Z1971,Z5718,Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R Z6829 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4514,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1395,(R Z5329 u20 20),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z5956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7006 u58 58),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4647 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),Z5458,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z6198,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3595,(R Z7340 u58 58),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,Z7737,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),Z5606,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2757 u56 56),(R Z6622 u59 59),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4327,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 Z1231 120),Z5245,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2032,Z5742,Z2032,Z2032⟩,⟨(R Z2995 u124 124),(R Z6857 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4534,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u76 Z1451 76),(R Z5366 u20 20),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2300 45),(R Z6006 u52 52),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,(R Z7066 u59 59),Z3359,Z3359⟩⟩,⟨⟨(R Z904 u20 20),Z4706,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5483 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3649,(R Z7514 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4195,(R (R (R Z7840 u52 52) u58 58) u59 59),(R u1 Z92 1)⟩,⟨Z1128,(R Z5166 u103 103),Z1128,Z1128⟩,⟨Z1867,Z5654,Z1867,Z1867⟩,⟨Z2780,Z6722,Z2780,Z2780⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4368,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5782,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6905,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4568,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z6058 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R (R Z7126 u28 28) u59 59),Z3460,Z3460⟩⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨(R u80 Z1649 80),Z5519,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2518 113),Z6454,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,Z7570,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4234,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1154,(R Z5195 u20 20),Z1154,Z1154⟩,⟨Z1943,(R Z5682 u103 103),Z1943,Z1943⟩,⟨(R u120 Z2869 120),(R Z6745 u58 58),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4416,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1352,Z5297,Z1352,Z1352⟩,⟨(R Z2184 u108 108),(R Z5823 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3237 u59 59),Z6974,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u80 Z711 80),Z4604,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),Z5430,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6124,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,Z7207,Z3531,Z3531⟩⟩,⟨⟨Z988,Z5092,Z988,Z988⟩,⟨Z1750,Z5541,Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z6500 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3825,Z7643,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R Z7654 u52 52),(R u1 Z15 1)⟩,⟨Z1020,Z5097,Z1020,Z1020⟩,⟨Z1755,Z5549,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z6514 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4250,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1169,(R Z5202 u20 20),Z1169,Z1169⟩,⟨Z1951,Z5700,Z1951,Z1951⟩,⟨(R u120 Z2878 120),Z6771,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨Z1357,Z5306,Z1357,Z1357⟩,⟨Z2189,(R Z5837 u103 103),Z2189,Z2189⟩,⟨(R Z3261 u128 128),(R (R Z6986 u28 28) u52 52),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4619,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3542,(R Z7239 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R (R Z7699 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z1037,Z5122,Z1037,Z1037⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6578 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4295 u20 20),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1197,Z5225,Z1197,Z1197⟩,⟨Z1976,(R Z5725 u103 103),Z1976,Z1976⟩,⟨(R u113 Z2939 113),Z6839,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4520,Z502,Z502⟩,⟨Z1407,(R Z5339 u20 20),Z1407,Z1407⟩,⟨(R u44 Z2244 44),Z5978,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3325,(R Z7014 u59 59),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4667,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5465 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6246,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3617,(R Z7371 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R Z7754 u52 52),(R u65 Z66 65)⟩,⟨Z1096,Z5148,Z1096,Z1096⟩,⟨Z1847,Z5619,Z1847,Z1847⟩,⟨Z2768,(R (R Z6664 u52 52) u58 58),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z302 8),(R Z4338 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u120 Z1240 120),Z5253,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u8 Z2045 8),Z5756,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3038,(R (R Z6872 u52 52) u59 59),Z3038,Z3038⟩⟩,⟨⟨Z551,Z4548,Z551,Z551⟩,⟨(R u29 Z1469 29),(R Z5373 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6016,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3397,(R Z7107 u28 28),Z3397,Z3397⟩⟩,⟨⟨Z921,Z4732,Z921,Z921⟩,⟨(R u93 Z1594 93),Z5493,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3677,Z7523,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z5173,Z1139,Z1139⟩,⟨(R u45 Z1873 45),Z5662,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2809 u56 56),Z6731,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z359 8),Z4386,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1329 u28 28) u58 58),Z5280,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R u44 Z2138 44),(R Z5795 u103 103),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6926 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4583,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5407 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z6078 u52 52),Z2329,Z2329⟩,⟨Z3467,Z7137,Z3467,Z3467⟩⟩,⟨⟨Z967,(R Z5079 u20 20),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6470 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3763,(R (R Z7582 u28 28) u52 52),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7664 u58 58),(R u65 Z21 65)⟩,⟨Z1024,Z5104,Z1024,Z1024⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R (R Z6528 u28 28) u59 59),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1175,Z5208,Z1175,Z1175⟩,⟨Z1960,(R Z5709 u103 103),Z1960,Z1960⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6818 u28 28),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z480 u12 12),Z4470,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1374,(R Z5316 u20 20),Z1374,Z1374⟩,⟨Z2229,Z5846,Z2229,Z2229⟩,⟨(R u64 Z3268 64),Z6992,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4627 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1529 93),Z5445,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z6146 u52 52),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3570,Z7323,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R (R Z7709 u28 28) u58 58),(R u1 Z38 1)⟩,⟨Z1041,Z5129,Z1041,Z1041⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,(R Z4310 u20 20),Z283,Z283⟩,⟨Z1201,Z5230,Z1201,Z1201⟩,⟨Z1987,(R Z5731 u103 103),Z1987,Z1987⟩,⟨Z2982,(R Z6845 u58 58),Z2982,Z2982⟩⟩,⟨⟨Z528,Z4526,Z528,Z528⟩,⟨Z1411,(R Z5350 u20 20),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5988 u28 28),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3335,(R (R Z7025 u52 52) u59 59),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4675,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5473 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3633,Z7493,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4182,(R Z7782 u52 52),(R u65 Z70 65)⟩,⟨Z1108,Z5156,Z1108,Z1108⟩,⟨Z1854,(R Z5627 u103 103),Z1854,Z1854⟩,⟨(R u120 Z2772 120),(R Z6682 u59 59),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z320,Z4350,Z320,Z320⟩,⟨Z1254,(R Z5260 u103 103),Z1254,Z1254⟩,⟨(R u120 Z2070 120),(R Z5763 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3044,(R Z6890 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4554,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1476 29),(R Z5381 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z6031,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R Z7112 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z927,Z5062,Z927,Z927⟩,⟨(R u64 Z1615 64),Z5501,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,Z7541,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z5181,Z1143,Z1143⟩,⟨(R Z1920 u103 103),Z5670,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2818 120),(R Z6737 u28 28),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4392 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1337,(R Z5286 u103 103),Z1337,Z1337⟩,⟨Z2170,Z5805,Z2170,Z2170⟩,⟨Z3204,(R Z6953 u52 52),Z3204,Z3204⟩⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨(R u93 Z1497 93),Z5420,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6086,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,Z7147,Z3495,Z3495⟩⟩,⟨⟨Z971,(R Z5083 u20 20),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3810,(R Z7633 u28 28),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨Z1029,Z5109,Z1029,Z1029⟩,⟨Z1770,(R Z5561 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z6538,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4272 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5212,Z1184,Z1184⟩,⟨Z1967,Z5715,Z1967,Z1967⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6823 u52 52),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z489 76),Z4495,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1390,(R Z5322 u20 20),Z1390,Z1390⟩,⟨Z2235,Z5862,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7001,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4642 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3589,Z7334,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4151,Z7733,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z5138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1823 44),(R Z5600 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2752,Z6610,Z2752,Z2752⟩⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨(R u8 Z1215 8),Z5238,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2002,Z5737,Z2002,Z2002⟩,⟨Z2992,Z6852,Z2992,Z2992⟩⟩,⟨⟨(R Z536 u12 12),Z4531,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5363 u20 20),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5996,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3352,Z7059,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4702,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5479,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z6372,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3642,(R Z7509 u58 58),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4188,(R Z7803 u52 52),(R u1 Z89 1)⟩,⟨Z1119,Z5160,Z1119,Z1119⟩,⟨Z1863,Z5646,Z1863,Z1863⟩,⟨(R u120 Z2776 120),Z6719,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4364,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5773,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3048 u124 124),(R Z6895 u52 52),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4560 u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R Z7120 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z932,Z5067,Z932,Z932⟩,⟨(R u80 Z1640 80),Z5514,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),(R Z6450 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3719,(R Z7552 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4223 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z5192,Z1147,Z1147⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨Z2831,(R Z6742 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4404,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1347,Z5292,Z1347,Z1347⟩,⟨Z2181,Z5816,Z2181,Z2181⟩,⟨(R Z3208 u128 128),(R Z6971 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4599,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,(R (R Z7161 u52 52) u59 59),Z3506,Z3506⟩⟩,⟨⟨Z984,Z5089,Z984,Z984⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6488 u59 59),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3820,(R Z7638 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4126 u20 20),(R Z7693 u28 28),(R u65 Z29 65)⟩,⟨Z1033,Z5116,Z1033,Z1033⟩,⟨Z1800,Z5567,Z1800,Z1800⟩,⟨(R u120 Z2666 120),Z6550,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u8 Z250 8),(R (R Z4284 u20 20) u103 103),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1193,Z5217,Z1193,Z1193⟩,⟨Z1972,Z5719,Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R Z6830 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4515,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1396,(R Z5331 u20 20),Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z5958,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3318,(R Z7007 u59 59),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4651,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1552,Z5459,Z1552,Z1552⟩,⟨(R u45 Z2396 45),Z6202,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3613,(R Z7341 u59 59),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,(R Z7738 u58 58),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5607,Z1831,Z1831⟩,⟨(R Z2760 u56 56),(R Z6654 u52 52),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4328,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1232,Z5246,Z1232,Z1232⟩,⟨(R u8 Z2034 8),Z5745,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2996 u124 124),Z6858,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4535,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1453 76),(R Z5367 u20 20),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2302 45),(R Z6008 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3361,Z7083,Z3361,Z3361⟩⟩,⟨⟨(R Z905 u20 20),Z4707,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5486 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6402,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3651,(R Z7517 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4196,(R Z7844 u59 59),(R u1 Z100 1)⟩,⟨Z1132,(R Z5167 u103 103),Z1132,Z1132⟩,⟨(R Z1868 u108 108),(R Z5655 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,Z6723,Z2785,Z2785⟩⟩,⟨⟨(R Z352 u103 103),Z4378,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z5272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5788,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6911 u52 52),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4570,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5397 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7128,Z3462,Z3462⟩⟩,⟨⟨Z953,(R Z5073 u20 20),Z953,Z953⟩,⟨(R Z1654 u128 128),Z5520,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),Z6458,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3737,(R Z7575 u58 58),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4235,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1155,(R Z5196 u20 20),Z1155,Z1155⟩,⟨Z1945,Z5687,Z1945,Z1945⟩,⟨(R u120 Z2870 120),(R Z6746 u59 59),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨(R Z2185 u108 108),(R Z5826 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3255,(R Z6976 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z712 80),Z4614,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6126 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3533,(R Z7227 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z1016,Z5093,Z1016,Z1016⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6502 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,Z7644,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7655,(R u1 Z18 1)⟩,⟨Z1021,Z5100,Z1021,Z1021⟩,⟨Z1756,Z5550,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z6520 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4251,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1171,(R Z5203 u20 20),Z1171,Z1171⟩,⟨Z1953,Z5701,Z1953,Z1953⟩,⟨(R u120 Z2879 120),Z6798,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z465,Z4452,Z465,Z465⟩,⟨Z1358,Z5312,Z1358,Z1358⟩,⟨(R u44 Z2198 44),Z5838,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3263,(R Z6987 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3543,(R (R Z7242 u28 28) u52 52),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z4136,(R (R Z7702 u28 28) u58 58),Z35⟩,⟨Z1038,Z5125,Z1038,Z1038⟩,⟨(R Z1814 u103 103),Z5579,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6580 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R Z4296 u20 20),Z267,Z267⟩,⟨Z1198,(R Z5227 u103 103),Z1198,Z1198⟩,⟨Z1980,(R Z5726 u103 103),Z1980,Z1980⟩,⟨Z2942,Z6840,Z2942,Z2942⟩⟩,⟨⟨Z504,(R Z4522 u103 103),Z504,Z504⟩,⟨Z1408,(R Z5341 u20 20),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5982,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3327,(R Z7022 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z830,Z4671,Z830,Z830⟩,⟨(R u29 Z1557 29),Z5466,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6248,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3618,(R Z7383 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4170,(R Z7761 u59 59),(R u65 Z67 65)⟩,⟨Z1101,(R Z5149 u103 103),Z1101,Z1101⟩,⟨Z1848,Z5620,Z1848,Z1848⟩,⟨Z2769,(R (R Z6668 u52 52) u59 59),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z308 8),(R Z4339 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u120 Z1242 120),Z5257,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2048 8),Z5759,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3041,(R Z6876 u59 59),Z3041,Z3041⟩⟩,⟨⟨Z556,Z4550,Z556,Z556⟩,⟨(R u29 Z1470 29),(R Z5375 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6018 u58 58),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,Z7108,Z3413,Z3413⟩⟩,⟨⟨Z922,(R Z5057 u20 20),Z922,Z922⟩,⟨(R u93 Z1595 93),Z5494,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6420,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3679,Z7531,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5176,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5663,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u56 56),Z6732,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4388,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1330 u28 28) u58 58),Z5283,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨Z3158,Z6947,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4584,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5410 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6080 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,(R Z7139 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z968,(R (R Z5080 u20 20) u103 103),Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6472 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3765,(R (R Z7585 u28 28) u58 58),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7665 u59 59),(R u65 Z22 65)⟩,⟨Z1025,Z5105,Z1025,Z1025⟩,⟨Z1762,Z5558,Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4260 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1179,Z5209,Z1179,Z1179⟩,⟨Z1962,Z5710,Z1962,Z1962⟩,⟨(R (R u120 Z2888 120) u128 128),Z6819,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z481 u12 12),Z4471,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z5317 u20 20),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6993,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4630 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6150,Z2382,Z2382⟩,⟨Z3572,Z7324,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4147,(R (R (R Z7720 u28 28) u52 52) u58 58),(R u1 Z39 1)⟩,⟨Z1042,(R Z5130 u103 103),Z1042,Z1042⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R Z6596 u59 59),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,(R Z4312 u20 20),Z290,Z290⟩,⟨Z1203,Z5233,Z1203,Z1203⟩,⟨Z1996,Z5732,Z1996,Z1996⟩,⟨Z2989,Z6848,Z2989,Z2989⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨Z1412,(R Z5351 u20 20),Z1412,Z1412⟩,⟨(R u44 Z2253 44),Z5990,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3337,(R Z7029 u59 59),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4676,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨Z3635,(R Z7501 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4183,(R (R Z7785 u52 52) u59 59),(R u65 Z71 65)⟩,⟨Z1111,(R Z5157 u103 103),Z1111,Z1111⟩,⟨Z1856,Z5638,Z1856,Z1856⟩,⟨(R u120 Z2773 120),(R Z6684 u59 59),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,Z4351,Z340,Z340⟩,⟨(R u29 Z1255 29),Z5261,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2073 120),(R Z5766 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3045,Z6891,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z593 76),Z4555,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1477 29),(R Z5385 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R Z7115 u58 58),Z3451,Z3451⟩⟩,⟨⟨Z928,Z5063,Z928,Z928⟩,⟨(R u64 Z1621 64),Z5502,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3688,Z7542,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z5182,Z1144,Z1144⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R u120 Z2820 120),Z6738,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4395,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1342,(R Z5287 u103 103),Z1342,Z1342⟩,⟨Z2171,Z5806,Z2171,Z2171⟩,⟨(R Z3205 u128 128),(R Z6956 u58 58),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4591 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z5421,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7149 u58 58),Z3498,Z3498⟩⟩,⟨⟨Z979,(R Z5086 u20 20),Z979,Z979⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3811,(R Z7634 u28 28),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨Z1030,Z5110,Z1030,Z1030⟩,⟨Z1788,(R Z5564 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2617 113),Z6540,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R Z4274 u20 20),Z244,Z244⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z1968,Z5716,Z1968,Z1968⟩,⟨(R (R u120 Z2892 120) u128 128),Z6824,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨Z1393,(R Z5325 u20 20),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z5868,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7003 u52 52),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4643 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3591,Z7335,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R Z7735 u52 52),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z5139,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5602,Z1825,Z1825⟩,⟨Z2754,Z6616,Z2754,Z2754⟩⟩,⟨⟨(R Z294 u72 72),Z4322,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1228,(R Z5239 u103 103),Z1228,Z1228⟩,⟨Z2003,Z5738,Z2003,Z2003⟩,⟨(R Z2993 u124 124),(R Z6853 u58 58),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4532,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1447 76),(R Z5364 u20 20),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5998,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4703,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5480,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R Z6378 u52 52),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4192 u20 20),(R Z7810 u59 59),(R u1 Z90 1)⟩,⟨Z1124,Z5163,Z1124,Z1124⟩,⟨(R Z1865 u108 108),Z5652,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,(R Z6720 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4366,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5267,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5778,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3049 u124 124),Z6896,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4564,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6054,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R (R Z7122 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z933,Z5068,Z933,Z933⟩,⟨(R u80 Z1644 80),Z5515,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),(R Z6451 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3726,(R Z7559 u59 59),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z139,(R Z4224 u103 103),Z139,Z139⟩,⟨Z1148,(R Z5193 u20 20),Z1148,Z1148⟩,⟨Z1938,Z5679,Z1938,Z1938⟩,⟨(R Z2839 u103 103),Z6743,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4414,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1348,Z5293,Z1348,Z1348⟩,⟨Z2182,(R Z5818 u103 103),Z2182,Z2182⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩,⟨⟨Z696,Z4602,Z696,Z696⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6122,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,(R Z7165 u59 59),Z3527,Z3527⟩⟩,⟨⟨Z985,Z5090,Z985,Z985⟩,⟨Z1737,Z5537,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6496 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3823,(R (R Z7640 u28 28) u58 58),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4128 u20 20),(R (R Z7694 u28 28) u58 58),(R u65 Z30 65)⟩,⟨Z1034,Z5117,Z1034,Z1034⟩,⟨Z1801,Z5571,Z1801,Z1801⟩,⟨(R u120 Z2667 120),Z6552,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4286 u20 20),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1194,Z5220,Z1194,Z1194⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z6831 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4516,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1401,(R (R Z5332 u20 20) u103 103),Z1401,Z1401⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,(R Z7010 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4655,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u45 Z2397 45),(R Z6210 u52 52),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3614,(R (R Z7347 u28 28) u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4158 u103 103),(R Z7742 u52 52),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z5143,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1833 44),Z5612,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2762 120),(R Z6656 u52 52),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨(R u120 Z1234 120),Z5247,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u8 Z2037 8),Z5746,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2997,(R Z6860 u58 58),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z546 76),Z4536,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1456 76),(R Z5368 u20 20),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2303 45),Z6010,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3392,Z7087,Z3392,Z3392⟩⟩,⟨⟨(R Z906 u20 20),Z4708,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5487 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6404,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3671,(R (R Z7519 u28 28) u58 58),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1133,(R Z5170 u103 103),Z1133,Z1133⟩,⟨(R Z1869 u108 108),Z5657,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R Z6725 u52 52),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),Z4379,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1304,Z5276,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z5790 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6914 u58 58),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4571,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5398 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7129,Z3463,Z3463⟩⟩,⟨⟨(R Z959 u20 20),(R Z5074 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z6460,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3738,(R Z7578 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4236,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1158,(R Z5197 u20 20),Z1158,Z1158⟩,⟨Z1946,Z5688,Z1946,Z1946⟩,⟨(R u120 Z2872 120),Z6752,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4426,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5301,Z1354,Z1354⟩,⟨(R Z2186 u108 108),(R Z5827 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3258 u128 128),(R Z6979 u58 58),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z722,Z4615,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z6128 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3536,Z7233,Z3536,Z3536⟩⟩,⟨⟨Z1017,(R Z5094 u103 103),Z1017,Z1017⟩,⟨Z1752,(R Z5543 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2587 49),(R Z6504 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3854,(R Z7646 u52 52),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7657 u58 58),(R u65 Z19 65)⟩,⟨Z1022,Z5101,Z1022,Z1022⟩,⟨Z1759,(R Z5551 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R (R Z6525 u28 28) u59 59),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,(R Z4254 u20 20),Z194,Z194⟩,⟨Z1172,(R Z5206 u20 20),Z1172,Z1172⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨(R u120 Z2882 120),Z6809,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z476,Z4462,Z476,Z476⟩,⟨Z1359,(R Z5313 u20 20),Z1359,Z1359⟩,⟨Z2204,Z5842,Z2204,Z2204⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6989 u28 28) u58 58),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4623 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5442,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6139,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3564,(R Z7285 u59 59),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,(R (R Z7703 u28 28) u59 59),(R u1 Z36 1)⟩,⟨Z1039,Z5126,Z1039,Z1039⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,(R Z4306 u20 20),Z281,Z281⟩,⟨Z1199,Z5228,Z1199,Z1199⟩,⟨Z1983,(R Z5727 u103 103),Z1983,Z1983⟩,⟨Z2978,(R Z6842 u52 52),Z2978,Z2978⟩⟩,⟨⟨Z510,(R Z4523 u103 103),Z510,Z510⟩,⟨Z1409,(R Z5345 u20 20),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z5984,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3328,(R Z7023 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4672,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5468,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6274,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3619,(R (R Z7386 u52 52) u59 59),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4171,(R Z7770 u52 52),(R u65 Z68 65)⟩,⟨Z1102,Z5152,Z1102,Z1102⟩,⟨Z1850,Z5624,Z1850,Z1850⟩,⟨Z2770,Z6674,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z309 8),(R Z4340 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u120 Z1245 120),Z5258,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2067,Z5760,Z2067,Z2067⟩,⟨Z3042,Z6885,Z3042,Z3042⟩⟩,⟨⟨Z557,Z4551,Z557,Z557⟩,⟨(R u29 Z1473 29),(R Z5377 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6022 u59 59),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7109,Z3417,Z3417⟩⟩,⟨⟨Z923,Z5058,Z923,Z923⟩,⟨Z1604,Z5497,Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R Z6426 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,Z7534,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,Z5177,Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z5666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2815 120),Z6735,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4390 u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1332 u58 58),Z5284,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u44 Z2151 44),Z5801,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3183 u58 58),Z6950,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4586,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5411 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7143 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z969,(R Z5081 u20 20),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3767,Z7588,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7680 u59 59),(R u65 Z23 65)⟩,⟨Z1026,Z5106,Z1026,Z1026⟩,⟨Z1763,(R Z5559 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z6535,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4262 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5210,Z1180,Z1180⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨(R u120 Z2889 120),Z6820,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4476,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z5318 u20 20),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2231,Z5855,Z2231,Z2231⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6995 u52 52),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z776,(R Z4631 u103 103),Z776,Z776⟩,⟨(R u93 Z1531 93),Z5453,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3574,(R Z7326 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4148,(R (R (R Z7721 u28 28) u52 52) u59 59),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z5133,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1820 44),Z5598,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2731,(R Z6606 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z291,Z4314,Z291,Z291⟩,⟨(R u8 Z1204 8),Z5234,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1999,Z5733,Z1999,Z1999⟩,⟨Z2990,(R Z6850 u52 52),Z2990,Z2990⟩⟩,⟨⟨(R Z533 u12 12),Z4528,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1442 76),(R Z5352 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5992,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3339,Z7041,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4686,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5475,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6362,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3639,Z7503,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z4186,(R Z7789 u59 59),Z87⟩,⟨Z1114,Z5158,Z1114,Z1114⟩,⟨Z1857,Z5642,Z1857,Z1857⟩,⟨(R u120 Z2774 120),(R (R Z6704 u58 58) u59 59),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z343,Z4352,Z343,Z343⟩,⟨(R u29 Z1266 29),Z5262,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5767 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3046 u124 124),Z6892,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4556,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1483 29),(R Z5388 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6038,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R Z7116 u59 59),Z3452,Z3452⟩⟩,⟨⟨Z930,Z5064,Z930,Z930⟩,⟨(R (R Z1627 u16 16) u28 28),Z5508,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2513 113),(R Z6440 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,(R Z7543 u58 58),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,Z5185,Z1145,Z1145⟩,⟨Z1925,(R Z5672 u103 103),Z1925,Z1925⟩,⟨(R u120 Z2822 120),Z6739,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4402,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1344,(R Z5290 u103 103),Z1344,Z1344⟩,⟨Z2179,Z5809,Z2179,Z2179⟩,⟨(R Z3206 u128 128),Z6959,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4592 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z5422,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6108,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3500,(R Z7150 u59 59),Z3500,Z3500⟩⟩,⟨⟨Z980,(R Z5087 u20 20),Z980,Z980⟩,⟨Z1723,(R Z5534 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R Z6481 u58 58),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3813,(R Z7635 u28 28),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R (R Z7691 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z1031,Z5113,Z1031,Z1031⟩,⟨Z1789,(R Z5565 u103 103),Z1789,Z1789⟩,⟨(R u120 Z2660 120),(R Z6546 u52 52),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z247,(R Z4276 u20 20),Z247,Z247⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z1969,(R Z5717 u103 103),Z1969,Z1969⟩,⟨Z2893,(R Z6826 u58 58),Z2893,Z2893⟩⟩,⟨⟨Z495,Z4506,Z495,Z495⟩,⟨Z1394,(R Z5326 u20 20),Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z5954,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3280 64),Z7004,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4644 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),Z6186,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3594,(R Z7337 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,Z7736,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z5140 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),Z5603,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2756 u56 56),(R Z6620 u58 58),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4326,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1229,Z5242,Z1229,Z1229⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨(R Z2994 u124 124),(R Z6854 u59 59),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4533,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1450,(R (R Z5365 u20 20) u103 103),Z1450,Z1450⟩,⟨(R u45 Z2297 45),Z6000,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,(R Z7062 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5482 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6382,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3647,(R Z7513 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4194,(R (R Z7835 u52 52) u59 59),(R u1 Z91 1)⟩,⟨Z1127,Z5164,Z1127,Z1127⟩,⟨(R Z1866 u108 108),Z5653,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,Z6721,Z2779,Z2779⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4367,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5781,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3050 u124 124),(R Z6898 u58 58),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4566,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R (R Z7125 u28 28) u58 58),Z3458,Z3458⟩⟩,⟨⟨Z934,Z5071,Z934,Z934⟩,⟨(R u80 Z1646 80),Z5516,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),(R Z6452 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R Z7567 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨Z1149,(R Z5194 u20 20),Z1149,Z1149⟩,⟨Z1940,(R Z5681 u103 103),Z1940,Z1940⟩,⟨(R u120 Z2867 120),Z6744,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4415,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1349,Z5296,Z1349,Z1349⟩,⟨(R Z2183 u108 108),(R Z5822 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,Z6973,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z708 80),Z4603,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),Z5429,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z6123,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3528,Z7203,Z3528,Z3528⟩⟩,⟨⟨Z986,Z5091,Z986,Z986⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6498 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3824,(R (R Z7641 u28 28) u59 59),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R (R Z7695 u28 28) u59 59),(R u65 Z31 65)⟩,⟨Z1035,Z5118,Z1035,Z1035⟩,⟨Z1811,Z5572,Z1811,Z1811⟩,⟨(R u120 Z2673 120),Z6554,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4293 u20 20),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1195,Z5221,Z1195,Z1195⟩,⟨Z1974,Z5723,Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R (R Z6833 u28 28) u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4518,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1404,(R Z5333 u20 20),Z1404,Z1404⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨Z3320,Z7011,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z819 80),Z4656,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z5463,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6214,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3615,(R (R Z7351 u28 28) u59 59),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4159 u103 103),Z7743,(R u65 Z64 65)⟩,⟨Z1091,Z5146,Z1091,Z1091⟩,⟨(R u44 Z1836 44),Z5616,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2763 120),(R Z6658 u52 52),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4334,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 Z1236 120),Z5249,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2039 8),Z5752,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2998 u124 124),(R Z6861 u59 59),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4546,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1461 u124 124),(R Z5371 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2304 45),Z6012,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3393,(R Z7092 u58 58),Z3393,Z3393⟩⟩,⟨⟨(R Z907 u20 20),Z4730,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z5488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6408 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R (R Z7520 u28 28) u59 59),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4199,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,(R Z5171 u103 103),Z1134,Z1134⟩,⟨(R Z1870 u108 108),Z5658,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2803,Z6726,Z2803,Z2803⟩⟩,⟨⟨(R u8 Z356 8),Z4380,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1307,(R Z5277 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R Z5791 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6920,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4572,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5403 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6068,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R Z7131 u52 52),Z3464,Z3464⟩⟩,⟨⟨(R Z960 u20 20),(R Z5077 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6462,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3741,(R Z7579 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4246,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1161,(R (R Z5200 u20 20) u103 103),Z1161,Z1161⟩,⟨Z1948,Z5692,Z1948,Z1948⟩,⟨(R u120 Z2873 120),Z6756,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨Z2187,(R Z5830 u103 103),Z2187,Z2187⟩,⟨(R Z3259 u128 128),(R Z6980 u59 59),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u29 Z1507 29),(R Z5435 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6130,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3538,(R Z7235 u58 58),Z3538,Z3538⟩⟩,⟨⟨Z1018,Z5095,Z1018,Z1018⟩,⟨Z1753,Z5545,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R (R Z6510 u28 28) u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3861,(R Z7649 u58 58),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33773 ok33773)
