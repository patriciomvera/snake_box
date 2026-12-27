import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s27422 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 711647910458277904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 1144026466008154188) (lf 3691372583) (lf 3691372583)) (node (lf 106115691389105) (lf 7231790284410349322248) (lf 106115691389105) (lf 106115691389105)) (lf 1892547)) (node (node (lf 1006739467) (lf 1008906378532118582) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 129751768203276) (lf 128107132035209) (lf 128107132035209)) (lf 140203773485231)) (node (node (lf 79724190736521) (lf 9371720687753653223440) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568007182266614972436) (lf 9371909859828724056118) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 1044917585512824854) (lf 5839167571) (lf 5839167571)) (lf 16376496316)) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 81372450611220) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 1089541) (lf 918817891968114712) (lf 1089541) (lf 1089541)) (node (lf 7046897703) (lf 6715425577628246376478) (lf 7046897703) (lf 7046897703)) (node (lf 46734412161093) (lf 114358336749576) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477)) (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 7527091332868290822190) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 135249460641806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1108019665060905138)) (node (node (lf 1543675923) (lf 7527136352371890192400) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 139651399532616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916741) (lf 130853024677926) (lf 14295916741) (lf 14295916741)) (lf 3187075)) (node (node (lf 10268893333) (lf 819742004069449758) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 15570526312) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 8560118003799113007142) (lf 15101305037) (lf 15101305037)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 1335452) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 7896107270340352737310) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 747672313524437000) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638257831)) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622097) (lf 139649654702126) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132620) (lf 135249863294996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543)) (node (node (lf 117108525703317) (lf 819740904289386520) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 10402988040) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 129754720993336) (lf 14430134471) (lf 14430134471)) (lf 3522841)) (node (node (lf 990878240020267148) (lf 810743600907714606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 1107975678689460260) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 7305793459875714990136) (lf 6376054815) (lf 6376054815)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 7822203208151649861676) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512069) (lf 882780302345797640) (lf 13490512069) (lf 13490512069)) (lf 16040943787)) (node (node (lf 783713206245908614) (lf 810733704497758224) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 108861718052886) (lf 5436448785) (lf 5436448785)) (lf 140204310192311)) (node (node (lf 47830836387863) (lf 7895981166252251250712) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 828747552983023628) (lf 4362543159) (lf 4362543159)) (node (lf 1843413) (lf 13288603718) (lf 1843413) (lf 1843413)) (lf 3391797)) (node (node (lf 1351843) (lf 864791194482769974) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 1044936279022436408) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088905808) (lf 8560226107782356140102) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3195253)))) (node (node (node (node (lf 1335429) (lf 954842291477438480) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 1144031963566293078) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115624304816) (lf 9002677715489687502856) (lf 106115624304816) (lf 106115624304816)) (lf 1925283)) (node (node (lf 11476787339) (lf 918839882200670272) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 9371864818334892130348) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 738667313292935180) (lf 15772262603) (lf 15772262603)) (lf 131407344877742)) (node (node (lf 114908697059465) (lf 7822203192758487072784) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 7822338327135587500096) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 107763145932836) (lf 16309215443) (lf 16309215443)) (lf 2089087)) (node (node (lf 7896026205551489900678) (lf 9371810764144247308312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 11007123492) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 8560081973902582349860) (lf 1827027) (lf 1827027)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 1143997876692082712) (lf 4630585349) (lf 4630585349)) (node (lf 7046832165) (lf 9371756724247253647390) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901)) (node (node (lf 112710479126669) (lf 963882476215304259) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 7822284274044454305838) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 792711608333107214) (lf 114912724082829) (lf 114912724082829)) (lf 13724904574675183108148)) (node (node (lf 12013723795) (lf 7822338300747308433424) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 117661435084876) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803989) (lf 107763951239216) (lf 14832803989) (lf 14832803989)) (lf 3482023)) (node (node (lf 10268876937) (lf 963857192145567774) (lf 10268876937) (lf 10268876937)) (node (lf 1400987) (lf 16375832692) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 7231952435987167510576) (lf 1810645) (lf 1810645)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 819741998096760862) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959)) (node (node (lf 2080497675) (lf 17046986878) (lf 2080497675) (lf 2080497675)) (node (lf 4362477585) (lf 9371765743541136310324) (lf 4362477585) (lf 4362477585)) (node (lf 5436399631) (lf 7674674278363839266836) (lf 5436399631) (lf 5436399631)) (lf 13798700558169410289718)) (node (node (lf 117108525670533) (lf 954848893110747160) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418967) (lf 828747552714588168) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 108864805060676) (lf 14430036119) (lf 14430036119)) (lf 3473695)) (node (node (lf 1302559) (lf 954858788983832622) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1044926383417786406) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 882806690624864312) (lf 17114603743) (lf 17114603743)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 11677319203) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 7084360466799689891884) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (lf 13429720636300764741676)) (node (node (lf 26939175854093) (lf 10470162448) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 135249997512726) (lf 53331750395977) (lf 53331750395977)) (lf 16577896633)) (node (node (lf 87421443301523) (lf 6715398552731947221016) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 1044920335097200652) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745049) (lf 13959692368) (lf 1745049) (lf 1745049)) (lf 3522869)) (node (node (lf 1351717) (lf 12215091254) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 936856485035114564) (lf 17114325175) (lf 17114325175)) (lf 942181) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 9663963152) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 7822194193255813709854) (lf 3288653861) (lf 3288653861)) (node (lf 581699) (lf 7674521149379438624776) (lf 581699) (lf 581699)) (lf 7047258181)) (node (node (lf 42334217707533) (lf 12886237248) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 117659287601196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388921925) (lf 6789077437138304417806) (lf 44535388921925) (lf 44535388921925)) (lf 7986913395)) (node (node (lf 114910844559501) (lf 6715425569931664982032) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025301) (lf 9371900858127027437632) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 129753378816036) (lf 64327135158341) (lf 64327135158341)) (lf 115457138711704186097745982)) (node (node (lf 31337759301641) (lf 116558433779736) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007679) (lf 12349300792) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 8781532974780047196196) (lf 1728667) (lf 1728667)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 105563585798208) (lf 4630683653) (lf 4630683653)) (node (lf 3825606665) (lf 7822239229252087496734) (lf 3825606665) (lf 3825606665)) (node (lf 8412634141899923931268) (lf 6789140484234552836104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167)) (node (node (lf 112711552966797) (lf 13691805772) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 7527172397661583638574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 6789077440436839301140) (lf 130306155323589) (lf 130306155323589)) (lf 2007269)) (node (node (lf 46732801155093) (lf 9371900831738748370960) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 9371909876321398472788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 129754184122416) (lf 134704470204565) (lf 134704470204565)) (lf 3244301)) (node (node (lf 253979) (lf 810742501396086828) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 792723697592205339) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 828759097049808944) (lf 1810589) (lf 1810589)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 954849988058832926) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 117658348077086) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 7305739390291907379208) (lf 44535120453641) (lf 44535120453641)) (lf 1621353597059760200)) (node (node (lf 87420906365063) (lf 5829855753602429288464) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 105565196386356) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879407054918) (lf 9076680871163843870740) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17114783975)) (node (node (lf 7822230220957885309074) (lf 6641539518842936737816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 1044920334828765192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 130855037943876) (lf 15101255893) (lf 15101255893)) (lf 3375405)) (node (node (lf 10551960982613777399822) (lf 819754098697355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 882802294390292528) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 8560226100085774745656) (lf 17114587295) (lf 17114587295)) (lf 3211625))) (node (node (node (lf 84122371432581) (lf 900827139937992756) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 666609719254876172) (lf 14027399365) (lf 14027399365)) (lf 15906676909)) (node (node (lf 44531361882121) (lf 6715326490739862650896) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 9371810780636921724982) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 7305739397988488773654) (lf 114912724066449) (lf 114912724066449)) (lf 2007273)) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 675618017685717006) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008923978503880856) (lf 15570305128) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3359035)) (node (node (lf 125906229502117) (lf 963875883843240000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1044949473161969744) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 1143993478645571600) (lf 1597579) (lf 1597579)) (node (lf 3825606695) (lf 7895990176750040891422) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 96766150443016) (lf 1630403) (lf 1630403)) (lf 7852564517)) (node (node (lf 95117487743115) (lf 918844280247222339) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524477583) (lf 7896017207143898185774) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 107761669537806) (lf 59928820162573) (lf 59928820162573)) (lf 16443662515)) (node (node (lf 7674638247921714299016) (lf 7084369458605781860368) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857885867424759972) (lf 139650862661696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 96768163708966) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204243140798)) (node (node (lf 1261038683667218440) (lf 139648178307096) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548467) (lf 13288128539) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 8560081975002093977638) (lf 6510321749) (lf 6510321749)) (lf 3408207))) (node (node (node (lf 11074084997) (lf 116559172567124) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 5839069255) (lf 6789149491433807593480) (lf 5839069255) (lf 5839069255)) (lf 7449927751)) (node (node (lf 7527046286980976582794) (lf 1144030862041055299) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 108861583835156) (lf 130305886822541) (lf 130305886822541)) (lf 16443416757)) (node (node (lf 99516339626131) (lf 711654513232298008) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 139652339056726) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 107764488110136) (lf 65426780905495) (lf 65426780905495)) (lf 3227925)) (node (node (lf 1269899) (lf 954857689472204844) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 891802896575283236) (lf 1581245) (lf 1581245)) (node (lf 8523620447) (lf 882802292578353200) (lf 8523620447) (lf 8523620447)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 139648580960286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 7305793433487435923464) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 6420178585566483398790) (lf 9371630615761105649680) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 7896125296833490157620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322920488879407022094) (lf 1044916486001197076) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577781943)) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9396248588) (lf 1515577) (lf 1515577)) (node (lf 1843415) (lf 127556637229126) (lf 1843415) (lf 1843415)) (lf 3359023)) (node (node (lf 999903581552459926) (lf 954862087518715956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 1071953475719790619) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 8560181070686570725444) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260781))) (node (node (node (lf 900799099506311300) (lf 12080144436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490495625) (lf 101164465455116) (lf 13490495625) (lf 13490495625)) (lf 1957999)) (node (node (lf 10035389073414974177288) (lf 7084324422609508073488) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 7674728322658879438870) (lf 114912656949392) (lf 114912656949392)) (lf 135256306679992)) (node (node (lf 100615985488007) (lf 98966247473176) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 828747553117241358) (lf 12416639129) (lf 12416639129)) (node (lf 778323) (lf 15972958318) (lf 778323) (lf 778323)) (lf 3408193)) (node (node (lf 1026915284114751620) (lf 13423050824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806492703664705601592) (lf 78074452492296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1876163) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 878288798419763216) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 963886878959517780) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 7305577260705321746440) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892515)) (node (node (lf 9597722763) (lf 12215148598) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 130851279847436) (lf 15638012041) (lf 15638012041)) (lf 140203773452463)) (node (node (lf 97316511015053) (lf 6641611572038928285712) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593222676) (lf 123157516910646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 91270471270436) (lf 14430150867) (lf 14430150867)) (lf 16376365244)) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 81372451397652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 3547567))) (node (node (node (lf 872488965) (lf 10939990040) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 7084360459103108497438) (lf 7046750217) (lf 7046750217)) (node (lf 55531042086981) (lf 127552476479496) (lf 55531042086981) (lf 55531042086981)) (lf 15638241445)) (node (node (lf 95117487743109) (lf 1144024264971190339) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105872015) (lf 100067235512366) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 9530507278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157)) (node (node (lf 10134659219) (lf 7822284257551779889168) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7896161338824648720460) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 135251071254566) (lf 16443416787) (lf 16443416787)) (lf 3293443)) (node (node (lf 101715094462601) (lf 864778000343236638) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 7305793449980110340134) (lf 1843421) (lf 1843421)) (lf 3473749))) (node (node (node (lf 11074183301) (lf 1278019) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 109961766567966) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 6789194527430081380360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527)) (node (node (lf 2080514063) (lf 15033172035) (lf 2080514063) (lf 2080514063)) (node (lf 4362477613) (lf 7084369478396991160372) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 9933160468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975260759)) (node (node (lf 99516071190661) (lf 864776900563173400) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 738675560167014408) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 130854232637496) (lf 14430134423) (lf 14430134423)) (lf 3359007)) (node (node (lf 990895282651873428) (lf 819750800162471982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548461) (lf 792724804284579878) (lf 1548461) (lf 1548461)) (node (lf 1040479) (lf 7674728341350577111096) (lf 1040479) (lf 1040479)) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 954857684640227372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 7674737322161552801800) (lf 128106595147973) (lf 128106595147973)) (lf 1071986469458493610)) (node (node (lf 783713206178758790) (lf 819740903752515600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 9371909858729212428340) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 114359276273686) (lf 6510223433) (lf 6510223433)) (lf 135805189939383)) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 882790748511567884) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101239449) (lf 127557308317776) (lf 15101239449) (lf 15101239449)) (lf 3424565)) (node (node (lf 1368227) (lf 918834390011314230) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 1071957876786708536) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 936857582734803014) (lf 15101321425) (lf 15101321425)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 963849490866397200) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15033663584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 82472499068936) (lf 106115624272048) (lf 106115624272048)) (lf 1990851)) (node (node (lf 13624270987) (lf 954868679756505152) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 7896161321232462676012) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 7305739392490930634764) (lf 13758980235) (lf 13758980235)) (lf 139654017663150)) (node (node (lf 114910844559503) (lf 7895990169053459496976) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447589) (lf 7896125303430559924288) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 108862657576996) (lf 14430134419) (lf 14430134419)) (lf 70927023792239)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 11006861348) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 792723702961012772) (lf 1827019) (lf 1827019)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 86871888125982) (lf 2483134469) (lf 2483134469)) (node (lf 3825508361) (lf 7084369466302363254814) (lf 3825508361) (lf 3825508361)) (node (lf 97926681115943859833552900) (lf 9127854088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845)) (node (node (lf 112711552868493) (lf 1008918473160097859) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 7896071250339426730030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 7674737325460087685134) (lf 112713566560397) (lf 112713566560397)) (lf 1675403389523623988)) (node (node (lf 14161207443) (lf 112159850332176) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 123158993305676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416773) (lf 108863462883376) (lf 16443416773) (lf 16443416773)) (lf 3547567)) (node (node (lf 12416393365) (lf 10604478494) (lf 12416393365) (lf 12416393365)) (node (lf 855787295240175770) (lf 16510050422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832803997) (lf 7305739412282139934768) (lf 14832803997) (lf 14832803997)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 900806791725080606) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 9371864810638310735902) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 8560081958509419560968) (lf 57729259987013) (lf 57729259987013)) (lf 16577781927)) (node (node (lf 25840603750407) (lf 17046683715) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751783085) (lf 7527136372163099492404) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747471) (lf 7305793440084505690132) (lf 7449747471) (lf 7449747471)) (lf 17114783987)) (node (node (lf 117110136348821) (lf 963856092365504536) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 114362363281476) (lf 16577650839) (lf 16577650839)) (lf 3490079)) (node (node (lf 10551816850382935736334) (lf 963865988238589998) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 1062940781927301158) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 7674737348549831868472) (lf 15101321375) (lf 15101321375)) (lf 3162467))) (node (node (node (lf 4899086345) (lf 11678277678) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 936823497874341896) (lf 15638012103) (lf 15638012103)) (lf 15906726093)) (node (node (lf 44531361898509) (lf 1144000076923781136) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 7527136373262611120182) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 10067378198) (lf 44535388905489) (lf 44535388905489)) (lf 2023657)) (node (node (lf 87421443301511) (lf 7084333434206809341976) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 1062934733606715404) (lf 3825639449) (lf 3825639449)) (node (lf 1843401) (lf 129757942218856) (lf 1843401) (lf 1843401)) (lf 3359031)) (node (node (lf 3557138469) (lf 1144014371380248630) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 1044942876092203076) (lf 12819226783) (lf 12819226783)) (lf 827459) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (node (lf 3825524773) (lf 94568603549726) (lf 3825524773) (lf 3825524773)) (node (lf 614467) (lf 8559964864919107715080) (lf 614467) (lf 614467)) (lf 7852630117)) (node (node (lf 9887797105876965343236) (lf 12885450816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 7674521152677973508110) (lf 42336231399437) (lf 42336231399437)) (lf 7986896979)) (node (node (lf 114910844559497) (lf 7084360451406527102992) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 130852890460196) (lf 46734814781461) (lf 46734814781461)) (lf 115457101795695841518534718)) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 13153894427) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1044925282094219300) (lf 1663131) (lf 1663131)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 109962102800456) (lf 4630814725) (lf 4630814725)) (node (lf 7046897713) (lf 100066161770526) (lf 7046897713) (lf 7046897713)) (node (lf 8412670170696942895236) (lf 8560027915313891016712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274567)) (node (node (lf 6346382602072256233604) (lf 1144026463994478659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7674521155976508391444) (lf 114912724033677) (lf 114912724033677)) (lf 2007253)) (node (node (lf 83418980840614172431630340) (lf 117657408552976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 130853695766576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 1286299) (lf 819749700650844204) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 792723704772952100) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7305793455477668479024) (lf 1826911) (lf 1826911)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 1008893184392585246) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 9371909846634584522782) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 7674674271766769500168) (lf 57729259986953) (lf 57729259986953)) (lf 15638257865)) (node (node (lf 96217938927759) (lf 6420151563962208682000) (lf 96217938927759) (lf 96217938927759)) (node (lf 864788446912544912) (lf 9371810779537410097204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322848423588385046542) (lf 7674737328758622568468) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 17114783959)) (node (node (lf 7822230218758660702340) (lf 7084261376612771282968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 1071941932593037320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150857) (lf 135253084520516) (lf 14430150857) (lf 14430150857)) (lf 3391789)) (node (node (lf 86441664369572064459407374) (lf 864790094971142196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 936845489918836784) (lf 4228309023) (lf 4228309023)) (node (lf 1144037465621446814) (lf 936849886153408568) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3309929))) (node (node (node (lf 110510650499205) (lf 918833285130903604) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 90169349013516) (lf 128107132035269) (lf 128107132035269)) (lf 130307497500845)) (node (node (lf 44533509398541) (lf 7084261372214724771856) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 7896107283534492270646) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 7674674279463350894614) (lf 123709085556881) (lf 123709085556881)) (lf 16443580601)) (node (node (lf 100615985488019) (lf 6715425574329711493144) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 10403037198) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 130857722298476) (lf 778333) (lf 778333)) (lf 3391803)) (node (node (lf 125906229436549) (lf 12886179904) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862534705) (lf 1071984265065775208) (lf 70922862534705) (lf 70922862534705)) (lf 1892581) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 89620667891736) (lf 1335443) (lf 1335443)) (node (lf 3288653833) (lf 8264925058224903012382) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 101164197019656) (lf 1663171) (lf 1663171)) (lf 6778560549)) (node (node (lf 112709673787531) (lf 918844288233209928) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 98967723868206) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 114358739402766) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275)) (node (node (lf 936845489248256140) (lf 7527091316375616405520) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 101166210285606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140203706269886)) (node (node (lf 1261038683667202056) (lf 774706007795662878) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548459) (lf 13288824902) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 792724802472640550) (lf 6510321741) (lf 6510321741)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 116558702215235) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 7896071241543333707806) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 7231871349203642138632) (lf 127008023060679) (lf 127008023060679)) (lf 16040927463)) (node (node (lf 7527046286980775231620) (lf 14362001475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 9371900848231422787630) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 114359142055956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547861)) (node (node (lf 117108525670547) (lf 774704908015599640) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 139653010145376) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 108863999754296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277077)) (node (node (lf 103914386137229) (lf 963864888726962220) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 1044925283906158628) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 7674737344151785357360) (lf 6510338079) (lf 6510338079)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 1144001175226966046) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 6715398563727063498796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 7674728314962298044424) (lf 57729796874249) (lf 57729796874249)) (lf 15906726091)) (node (node (lf 711647915559436422) (lf 711654512695427088) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995960976) (lf 112162266251316) (lf 105564995960976) (lf 105564995960976)) (node (lf 1712209) (lf 96767089967126) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 17044108140563) (lf 6715389545532692463640) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 738675560435449868) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255833) (lf 129755660517446) (lf 15101255833) (lf 15101255833)) (lf 3457327)) (node (node (lf 999903581552459918) (lf 963869286773473332) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 882806692436803640) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088922204) (lf 891820486949388356) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3309933))) (node (node (node (lf 900803497552822404) (lf 1144013272338382900) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 9371765739143089799212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 108861046964236) (lf 128106595131529) (lf 128106595131529)) (lf 8523735147)) (node (node (lf 10035389090457605750796) (lf 7527046280379342618640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93089501971846011145191444) (lf 9371864823832450269238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734800) (lf 8560172038198548529174) (lf 123159329734800) (lf 123159329734800)) (lf 1040507)) (node (node (lf 118208171532423) (lf 7084369463003828371480) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 1044920335231418382) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 135256305746036) (lf 778315) (lf 778315)) (lf 3440961)) (node (node (lf 1026919682161262724) (lf 954875281658249292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664705601584) (lf 81372987424776) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1876131) (lf 3506559))))) (node (node (node (node (node (lf 1138821) (lf 864770297789153296) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 14228357204) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 7674512142180183867400) (lf 869299194305118384) (lf 869299194305118384)) (lf 1990891)) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 7896125292435443646508) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 135249326424076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017663206)) (node (node (lf 114908697059469) (lf 6715398548333900709904) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 96768029491236) (lf 16309199059) (lf 16309199059)) (lf 15839494332)) (node (node (lf 7896026205551489900690) (lf 7527136356769936703512) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 10403102742) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 747687706687225892) (lf 1810635) (lf 1810635)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (node (lf 3825606693) (lf 7527082316872943042590) (lf 3825606693) (lf 3825606693)) (node (lf 46734412128261) (lf 129751499767816) (lf 46734412128261) (lf 46734412128261)) (lf 16443613413)) (node (node (lf 112709673787525) (lf 954875282128011340) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 9371765740242601426990) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 8781388847497343172622) (lf 114912724082885) (lf 114912724082885)) (lf 1675403390463279156)) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 116561923440716) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916693) (lf 11141120038) (lf 14295916693) (lf 14295916693)) (lf 3318163)) (node (node (lf 10268893321) (lf 918821195871780894) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 15838699628) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1044926381605847078) (lf 15101304989) (lf 15101304989)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 1597596) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 7822338308443889827870) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7231916385199915925512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047)) (node (node (lf 3154255887) (lf 15033983072) (lf 3154255887) (lf 3154255887)) (node (lf 3288702993) (lf 7527091336166825705524) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 7231952420594004721684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975162455)) (node (node (lf 117110136316053) (lf 900805697582202904) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 747682759421771784) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038151) (lf 135252279214136) (lf 14967038151) (lf 14967038151)) (lf 3408159)) (node (node (lf 990895282651873420) (lf 864786796436258862) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548445) (lf 828753601303609382) (lf 1548445) (lf 1548445)) (node (lf 778271) (lf 8560172056890246201400) (lf 778271) (lf 778271)) (lf 3490145))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 9371729710346070769708) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 8560181037701221892104) (lf 14027399367) (lf 14027399367)) (lf 1941613)) (node (node (lf 1187857) (lf 864776900026302480) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 127553416003606) (lf 5436416017) (lf 5436416017)) (lf 9372058511608756486326)) (node (node (lf 47830836371475) (lf 9371720692151699734552) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655833) (lf 891797947766325260) (lf 3825655833) (lf 3825655833)) (node (lf 1745097) (lf 130855843250256) (lf 1745097) (lf 1745097)) (lf 3473717)) (node (node (lf 1400995) (lf 954863187030343734) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 891820488761327684) (lf 12819292335) (lf 12819292335)) (lf 15101305041) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 1008895936393117712) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 17046929534) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115490054320) (lf 7231799291609604079624) (lf 106115490054320) (lf 106115490054320)) (lf 1990819)) (node (node (lf 7453250302387237781643) (lf 1008911876090257472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 116559775957036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1053954476615417994) (lf 828739305840508940) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139654017630382)) (node (node (lf 97316510998665) (lf 95667175669776) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 114360215797796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 115457138711704186634747998)) (node (node (lf 13745439023113) (lf 7822338305145354944536) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 11141341222) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 8560118002699601379364) (lf 1826971) (lf 1826971)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 107213927710764) (lf 4630618117) (lf 4630618117)) (node (lf 7046897701) (lf 7379517371482252951582) (lf 7046897701) (lf 7046897701)) (node (lf 8412670172896167502018) (lf 6125057697579801018376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547813)) (node (node (lf 95118293049477) (lf 13691543628) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 105564793733166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 936826796409225230) (lf 130305886871693) (lf 130305886871693)) (lf 2007283)) (node (node (lf 7748434236364146507923) (lf 9371864802941729341456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295802005) (lf 114361021104176) (lf 14295802005) (lf 14295802005)) (lf 3211529)) (node (node (lf 12416393353) (lf 1144001177240715294) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 1269888) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 7674674293757002055728) (lf 1810637) (lf 1810637)) (lf 3473751))) (node (node (node (lf 1543626759) (lf 900827138461597726) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 116558836432926) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 792708309798223880) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959)) (node (node (lf 3154370575) (lf 17047249022) (lf 3154370575) (lf 3154370575)) (node (lf 97318524526737) (lf 7822284277342989189172) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449698375) (lf 7674728321559367811092) (lf 7449698375) (lf 7449698375)) (lf 16577880279)) (node (node (lf 6641530511650192507012) (lf 10470227992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 891797947497889800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 127556503011396) (lf 135804116164759) (lf 135804116164759)) (lf 3522847)) (node (node (lf 10551960965571011592206) (lf 11678220334) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1071947981182058534) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 8560181064089500958776) (lf 17114587351) (lf 17114587351)) (lf 3195235))) (node (node (node (lf 4899151881) (lf 13087653934) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 7822230229749414133804) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 1044909888931430408) (lf 13490512009) (lf 13490512009)) (lf 15906726061)) (node (node (lf 44531361898505) (lf 6420178585559972954128) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 7896071254737473241142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 6789149499130388987926) (lf 53331750395921) (lf 53331750395921)) (lf 16577798329)) (node (node (lf 100615985504407) (lf 7527055291976643887128) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 1071941932861472780) (lf 4362543129) (lf 4362543129)) (node (lf 1843353) (lf 130857453863016) (lf 1843353) (lf 1843353)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 918839887569453120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1071964473856475204) (lf 17114325167) (lf 17114325167)) (lf 843843) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 9371720695450234617886) (lf 2617548809) (lf 2617548809)) (node (lf 680003) (lf 90169080578056) (lf 680003) (lf 680003)) (lf 7315693637)) (node (node (lf 81000834017446539126980612) (lf 13087801408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 139649520484396) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 91268994875406) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691)) (node (node (lf 792713258540826760) (lf 98965710602256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322458773) (lf 9371909865326282195008) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 135250937036836) (lf 64327135043605) (lf 64327135043605)) (lf 140204243271902)) (node (node (lf 10330428896601853558792) (lf 9371909843336049639448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558540946620442) (lf 13154607172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 6789194543922755797030) (lf 999920077649821850) (lf 999920077649821850)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 109961632350275) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 9371765731446508404766) (lf 7046832137) (lf 7046832137)) (node (lf 8412670172895966150788) (lf 738665114269679624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535)) (node (node (lf 7526974222789667537028) (lf 1008922871206674499) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 7822338317239982850094) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 101165002326036) (lf 130306155323533) (lf 130306155323533)) (lf 2007221)) (node (node (lf 86321931657363) (lf 123154966773776) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 135251742343216) (lf 1761367) (lf 1761367)) (lf 3457297)) (node (node (lf 1302683) (lf 864785696924631084) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 828752501791981604) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 7674728336952530599984) (lf 6510338135) (lf 6510338135)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 123155906297886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 8560117987306438590472) (lf 57729796874309) (lf 57729796874309)) (lf 128108541542600)) (node (node (lf 96217938911371) (lf 7526956208386795044880) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961004) (lf 109963242962996) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920481182422974478) (lf 8560181044298291658772) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 17114783927)) (node (node (lf 7822230220957683957892) (lf 86871619387416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 698139315498287116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761493) (lf 13154385988) (lf 1761493) (lf 1761493)) (lf 3440941)) (node (node (lf 855771350710796430) (lf 900818891990171700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 1044931880975925296) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1044936277210497080) (lf 1843297) (lf 1843297)) (lf 3178861))) (node (node (node (lf 684626317392527492) (lf 954862082686738484) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 7527091331768779194412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 91268860657676) (lf 114912455598217) (lf 114912455598217)) (lf 15906480301)) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 109963377180726) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085524113) (lf 828744803398647830) (lf 123709085524113) (lf 123709085524113)) (lf 2007225)) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 738675560569667598) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 135255768875116) (lf 761939) (lf 761939)) (lf 3506491)) (node (node (lf 810742502000967812) (lf 1144019868938387520) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 76974940848136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1925349) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 85772108062744) (lf 1597587) (lf 1597587)) (node (lf 7046832167) (lf 95668115193886) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (lf 15906709733)) (node (node (lf 95118293049483) (lf 963880277192015939) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458762415) (lf 9371756733043346669614) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 127552879132686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577880243)) (node (node (lf 936845489248256136) (lf 100065222246416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002839869819446395028) (lf 116561655005256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 107763280150566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1148553160883421374)) (node (node (lf 84122774184073) (lf 783713207050420254) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 13288562758) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 7231952430489609371686) (lf 6241820749) (lf 6241820749)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 117658213859395) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 7674593206973476683784) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577798375)) (node (node (lf 7527046286980976582788) (lf 14362894422) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362477615) (lf 117659421818926) (lf 4362477615) (lf 4362477615)) (node (lf 8117504253868195217548) (lf 127553281785876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 86321931657349) (lf 783712107270357016) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 698134917183275016) (lf 135802505339063) (lf 135802505339063)) (node (lf 12617996332616565440534) (lf 114361557975096) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3424537)) (node (node (lf 121506572181645) (lf 11544002604) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 1062939682415673380) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 891809491833110576) (lf 778327) (lf 778327)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 918828887084204067) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 7084333445201925619756) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101424440460528091144) (lf 8560172030501967134728) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15906726059)) (node (node (lf 783705509597364358) (lf 774704907478728720) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105564995944592) (lf 116560312827956) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 101165136543766) (lf 5436448841) (lf 5436448841)) (lf 140204310421687)) (node (node (lf 17044108140551) (lf 7084324427007554584600) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655861) (lf 747682759690207244) (lf 3825655861) (lf 3825655861)) (node (lf 1761481) (lf 130855172161606) (lf 1761481) (lf 1761481)) (lf 3506479)) (node (node (lf 8191210140077751713934) (lf 12080873524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 891813891691561016) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695248) (lf 8560226106682844512324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 918834384642531382) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 114358605185036) (lf 15638077641) (lf 15638077641)) (lf 69826438324271)) (node (node (lf 10035389090457605750792) (lf 7822194185559232315408) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329702032) (lf 7674737329858134196246) (lf 123159329702032) (lf 123159329702032)) (lf 16443613405)) (node (node (lf 118209782210711) (lf 7379517368183718068248) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 1071941932995690510) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 16375611508) (lf 680011) (lf 680011)) (lf 3473729)) (node (node (lf 8412526040113556504708) (lf 963882480913006668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806492703664705568816) (lf 6051198663690790535176) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1925351) (lf 3539327))))) (node (node (node (node (node (lf 1204357) (lf 918813493921603600) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 14362574934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624304824) (lf 8559955857719852957704) (lf 106115624304824) (lf 106115624304824)) (lf 1925315)) (node (node (lf 13624254603) (lf 1144014369366499382) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 630859) (lf 9396289548) (lf 630859) (lf 630859)) (lf 1144045712696983726)) (node (node (lf 97316511015049) (lf 7084333429808762830864) (lf 97316511015049) (lf 97316511015049)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 101166076067876) (lf 14295916691) (lf 14295916691)) (lf 134156258083004)) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 738675561106538518) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 6789194542823244169252) (lf 1810587) (lf 1810587)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 98966650126366) (lf 3288637449) (lf 3288637449)) (node (lf 97926681079912863791333380) (lf 130851011411976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933)) (node (node (lf 95118293082253) (lf 954875276826345539) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 7527136368864564609070) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 738668412804562958) (lf 130306155323595) (lf 130306155323595)) (lf 1675403390463148084)) (node (node (lf 14161191059) (lf 109960827043856) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9371900864724097204300) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 101166881374256) (lf 16443482325) (lf 16443482325)) (lf 3449251)) (node (node (lf 12416393367) (lf 954849992890810398) (lf 12416393367) (lf 12416393367)) (node (lf 1466523) (lf 15973179502) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 1071947979370119206) (lf 14832804045) (lf 14832804045)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 139648446742595) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 7896125284738862252062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7305703361494888349704) (lf 1646665) (lf 1646665)) (lf 16040911015)) (node (node (lf 25840603750411) (lf 1144037459110920259) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416605713) (lf 100067638165556) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747527) (lf 7305739396888977145876) (lf 7449747527) (lf 7449747527)) (lf 69826975031351)) (node (node (lf 99516339626117) (lf 918820096091717656) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 792718755695558664) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650887) (lf 12349079608) (lf 16577650887) (lf 16577650887)) (lf 3440927)) (node (node (lf 8117414155484147122316) (lf 918829991964803118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 9076680890955053170744) (lf 8523603999) (lf 8523603999)) (lf 3514795))) (node (node (node (lf 1677860873) (lf 13087637548) (lf 1677860873) (lf 1677860873)) (node (lf 97318390243469) (lf 6715425585324827770924) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 891787501600555016) (lf 128107132035271) (lf 128107132035271)) (lf 59930162339885)) (node (node (lf 9346855575561) (lf 954848892573876240) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 139650057355316) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 130851950936086) (lf 6510223377) (lf 6510223377)) (lf 2023669)) (node (node (lf 47832447049751) (lf 6641611576436974796824) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 936833944040112140) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 135253889826896) (lf 14295834777) (lf 14295834777)) (lf 3506485)) (node (node (lf 1466531) (lf 963870386285101110) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 891820486613844036) (lf 12819292319) (lf 12819292319)) (lf 123709958095056) (lf 3211639)))) (node (node (node (node (lf 1204359) (lf 1008885487811190800) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7527046288075924013086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 7305586267904576503816) (lf 565315) (lf 565315)) (lf 8929278100447367282850)) (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9371900847131911159852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 936825696897597452) (lf 1679437) (lf 1679437)) (lf 1990771)) (node (node (lf 114908697043081) (lf 9371729694952907980816) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894)) (node (node (lf 31337759301653) (lf 112160387203096) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 11812429872) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 8781478931584518651940) (lf 1728715) (lf 1728715)) (lf 3375437))) (node (node (node (lf 2483200005) (lf 98966986522676) (lf 2483200005) (lf 2483200005)) (node (lf 7046733833) (lf 7527091324072197799966) (lf 7046733833) (lf 7046733833)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369543845)) (node (node (lf 112710479093893) (lf 13690830915) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651726) (lf 9371810776238875213870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 82473304375316) (lf 121510062301381) (lf 121510062301381)) (lf 16443662517)) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416725) (lf 127555160834096) (lf 16443416725) (lf 16443416725)) (lf 3195149)) (node (node (lf 828746454143238280) (lf 783720903631814700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 747687708499165220) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 8560118009296671146032) (lf 14832738461) (lf 14832738461)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 918821190502998046) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 9371900839435329765406) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 7231952413996934955016) (lf 57729796874311) (lf 57729796874311)) (lf 9076870068535266164902)) (node (node (lf 87420906365067) (lf 702645114417381392) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751783057) (lf 7896071253637961613364) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449665551) (lf 8560172037099036901396) (lf 7449665551) (lf 7449665551)) (lf 16577880247)) (node (node (lf 7822122132367603810436) (lf 6420178589958019465240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 936833943771676680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 1144009973333737518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 828759098861748272) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 891813889879621688) (lf 14967038111) (lf 14967038111)) (lf 3309923))) (node (node (node (lf 79791760533807327459983364) (lf 819754099167117364) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 7896017206044386557996) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 78074720927756) (lf 128106595147913) (lf 128106595147913)) (lf 15906676941)) (node (node (lf 26939175837705) (lf 6641539514444890226704) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 747680010105831446) (lf 53331750363153) (lf 53331750363153)) (lf 2023609)) (node (node (lf 118208171548823) (lf 7895990173451506008088) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 1098963530625744908) (lf 106115288719541) (lf 106115288719541)) (node (lf 1646745) (lf 135255500439656) (lf 1646745) (lf 1646745)) (lf 3506487)) (node (node (lf 99517413499013) (lf 954868684588482624) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 1044943975603830854) (lf 17114325151) (lf 17114325151)) (lf 942147) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 7084333437505344225310) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 7852564549)) (node (node (lf 86321394720907) (lf 1144019866924638272) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015240155303) (lf 6715425586424339398702) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 96766553096206) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547)) (node (node (lf 936828446616682632) (lf 9371756716550672252944) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 11006902308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204243271870)) (node (node (lf 1261038683667218452) (lf 123155503644696) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564861) (lf 13154345028) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 7231916401692590342182) (lf 1810525) (lf 1810525)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 112163273539660) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 7527136360068471586846) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 6494001586253917896712) (lf 1630279) (lf 1630279)) (lf 7986864231)) (node (node (lf 7527046280383705464964) (lf 14227767363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 112161863598126) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 107762072190996) (lf 121509793800333) (lf 121509793800333)) (lf 16443547829)) (node (node (lf 99516071190675) (lf 139647641436176) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 11812208688) (lf 65426781003847) (lf 65426781003847)) (lf 3522833)) (node (node (lf 1269907) (lf 918828892453175340) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 882795697320525860) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 8781532981377116962864) (lf 794719) (lf 794719)) (lf 3440987))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 9371954882630858309662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 828737106817253384) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 96217938911367) (lf 83572547584016) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318457409680) (lf 7822338320538517733428) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920488879407054862) (lf 8560226080294565445652) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577781975)) (node (node (lf 7822230220957885309060) (lf 9371657641756916432920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 10403020812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255881) (lf 114362497499206) (lf 15101255881) (lf 15101255881)) (lf 3457325)) (node (node (lf 999886538786652302) (lf 918833290499686452) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 1062946279485440048) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 7674737355146901635140) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3244397))) (node (node (node (lf 7379382255801213173892) (lf 12080930868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 7822239236948668891180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 96766418878476) (lf 15638012101) (lf 15638012101)) (lf 1067481769849749676)) (node (node (lf 10035244958226898321416) (lf 6420241635954756255760) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 7896125297933001785398) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 7305793441184017317910) (lf 123159329734856) (lf 123159329734856)) (lf 1908921)) (node (node (lf 118209782145171) (lf 7896017195049270280216) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 747682759824424974) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 135255903092846) (lf 761931) (lf 761931)) (lf 3375425)) (node (node (lf 1026919682631049378) (lf 954873082634993736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96718788228421268288241712) (lf 6789032397843495747592) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1990885) (lf 3441023)))) (node (node (node (node (lf 7158066364012550996100) (lf 711652308504789016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 9371729702649489375262) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (lf 16443580645)) (node (node (lf 112710479093899) (lf 13422362691) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 7084369475098456277038) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 130851414065166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16309182643)) (node (node (lf 936845489248239752) (lf 9371765723749927010320) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857884217955877012) (lf 117661166649416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 127554489745446) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 70927023611969)) (node (node (lf 101715094462613) (lf 810734804814692382) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 13959913552) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 7674674288259443916838) (lf 15101305045) (lf 15101305045)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 123155772080195) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 7527172388865490616350) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 8560036922513145774088) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257863)) (node (node (lf 1171471) (lf 1144031961552699459) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 123156980039726) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 130851816718356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443416757)) (node (node (lf 99516339658901) (lf 810733705034629144) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 698136016694919176) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 127555697705016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490073)) (node (node (lf 846763051944411276) (lf 1144008873822109740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548469) (lf 1071946881670430756) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 1044931879163985968) (lf 8523604055) (lf 8523604055)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 13355901063) (lf 13355901063)) (node (lf 97318390292621) (lf 7527055302971760164908) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 8781532959386884407304) (lf 114912455614661) (lf 114912455614661)) (lf 16040943819)) (node (node (lf 783713206245908618) (lf 783712106733486096) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 9371900851529957670964) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 107762206408726) (lf 6510223437) (lf 6510223437)) (lf 140204310323383)) (node (node (lf 30238650343447) (lf 7527046284777389129752) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 792718755963994124) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761433) (lf 135253218738246) (lf 1761433) (lf 1761433)) (lf 3375413)) (node (node (lf 303139) (lf 1144013271868620852) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 936849887965347896) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922192) (lf 936856483223175236) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3482023))) (node (node (node (lf 900803498022609028) (lf 954863182198366262) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488437388) (lf 7527172396562072010796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399305) (lf 127552744914956) (lf 14027399305) (lf 14027399305)) (lf 8523735087)) (node (node (lf 10035389090457605734408) (lf 94567664025616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 8560226081394077073430) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16376496348)) (node (node (lf 118209782145159) (lf 7527091320773662916632) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 10403086356) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506497)) (node (node (lf 1368103) (lf 13691486284) (lf 1368103) (lf 1368103)) (node (lf 11806492703664571351088) (lf 6789068426640514777096) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1990887) (lf 85771571191824))))))
set_option maxRecDepth 524288 in
private def p27422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fa78cc64d08da391a78bc10700e93ba60838eda9d470154707c6451c8d0a963138ee8853f0f94707420d80a6078c7518647053e0a941064f158f7e1762789c05306813c4624584c0841b083419ac33507551f4e01d847906a91e2e3e9878a9e1f061c00a80dc9cdb17347364e738b7239ca786c1e3041a082c19a82928683078c1a045478c92151a785c7bf0f3f1fbc3cf4f099d2a1654095850c9c8301847204429881e10a2773c65d1dcd0d0632583408a4b14942ca4f078c761952782c03b0c423a7c2b4807a8d53185c28a86a89e07093c30a849b1ddd3c060d48eff806e01ea76ec6211db93bf62e485e69dbb14b476e47718fe61dc41ca4efb8c3a3b8277cc6050d113bde0d4803700ed110620c863f08de110277ac6db06a510ce20b84329de716ac0e04ef18bea1a22774c41700823ba2777c6570cd13bb614c8e629dd71804301801e9dd312e421844b7896e12ac2ca4ee7852a098404482469dcb1b2c307446388c619523e6c7ed0f9a17c2771c1e304191c96392878a9dc3196433b43418682083272dc6590d11067e0cf8e5a9dbb105c76e4edf848a0eaa76ec0451db9399e3208e669dbb11dc2194edb835a01f276cc3ef0ba2076276bc003002618ac295843284d714b40a7425f84d6097c1d547d38fa6194276ac58b09751f4e3dd87d29c8701847214ed38c5614ac74f468d882e1a321aac1a500a201ea1a9c353073e0d520c0c00700060602768c003030510f620c843c9d9f120c03e432180b6110218ec32107320c722a3c54708793b362c0818987d21c620c2c189001e0612765c6d51cc93b267648ecb1a1e08ac69f4ecb845e08dc6834ec99846306c1168c149d8f078401f81f49d8b0f342dd8e8692f70dac1ae836712f53b0e1cb871a8eaf1f7c3ab4ec189c2263a75fc23b051d0cf631781fc83b70e741cb85cb03b50ce619e833907553af61f2834c9d77048c0c14dfd851e1bec6fe4eb989c22caa75bc12302a53ad604180dc9d63020c05b4e19836a38642ca413b82763ac2740c3df1d013ace19787f70edb1fac3b64eb18b560ff20e2c1b30389141628286a08fc31fb43f04eaf8106036a756c1e5047e007a755c3df08051f8e008860e8fbb1f743f14ea985c60eaa753c045029d3a960f186470c1d150e09585430a193a8e323805304153a8611e82a88f431fac3d04e9f882e11e401d84329c73077c71c81ec9d3b0f2c1fb4e9b8f7e176a213c40f084d3a6674c8e9b1a3e08446874e9b845208746814e999a0a34bc10b8d189d2f103c3088455084d3a5634b85949d271afc3814e918246053a747c4870b36127a05ec5d107de1c6a05cc0b9000a02f2701c3e71c053a1e74385da8dc3173437087189d1b06c41e9815f039d3a2e0d883d7019a0742744c5dd1d0f0fec742c7c50f8e1dfa0ecc1b503b13a0e2e48e7c9d0308f416582ae9cff16a435987069cfb0f8c38d4e7b8a7e1a563938746881b16b438241578e061c1434a86250c1d05460a8800702ad102e0f080390c5a0c3c0fd407f881a0e5c205407d80fe000c03e4e79808a10ba73bc65f091939d636587190b121a82739c5dd0e2239c63f887bc9c5f0b2c7174e6f8f821cf63f5873c9cdb0fb438e4e6b8c4210b2734c6230ca9399e0f1833f041939961f487169cc7078c320820a9cc30bac1d54e5f85c60d3a72ec04502a5396e0918186887f106421f47e5882e0784023801e8e4b1c943f24b7d96fa165272cc62f008e10c272bc7bb0f1510fe2a48465087d395609283aa811b06e40464293852e0a4c1d54e53812226f2728c419087d391e20c84409c871064723472b8e9a177439587c88e87390c3a14e4f8cf20aba726c4d31c971ca43a44e018c5219da3cdce010f35392632c8684841f083c323864b0e39391e32684409c8b078c1074de98b4a37a2721c7f30f7905260a4813b003d070e2d581c2888b10642224e41883219342224e3d836638f271dc3b708111fa63c387318fd21cc23ebc3b908111e5e0d98e3a8f131fcc3cb473b82661e243ee873a8f5f1fa43eb47698e561da23c2c7ed0f091e9e3f987a68e531ca43cd47538fde1d4a3d5c7c70f5d1c9e39387aa9c7f1ebc3e3876e9c6706cc7194e3d8b5e38ee1db81c49c731e2c3dd874e9c6f16b42614e35876a38926f5c5af1bd538ce2d883c5038938c62f985f50d0938be1da84029be30dec6f84e2d870e0cba715c357074a0aca714c0af0389389e0f281e70755389611e827a9c4702fc1594e21878619d43834e1f842e3452702c3c91c093876394873501f5386e06b81da9c3304ac0ec4e1785fe1de43b0c7ef0ec1385620d841d0b29384e280851a9c23140429f4e0f85c6383611e83bb0755382e1de813f07f938260e281c1077a054a703c28f07260cba702c2e1065d380e0da816d03b11a3631584328d171a2c2fe868c81c3030464b40df81be003407047cb8ffa0fdc3c0c72b0f011c8639087cb0be137f66fe87109c031f7c3fc4dff851e37f63fc875b8fbe1d6a3acc7f30eb137ee091801e9bf306d40ed4df78eee37d63f987429be71fec3a5c7c70e951fc63f987f09be30ecc2014def87f637b63f887f30eed37ae0d980b11bd30f040e243ff8b6e17720e1c1b30282070a1fec1b303850e161ff838507f9379e0d885bb079a073a2f0c4890975177e2f085730bbd379633183a90b29) (q (ReplayFast.packedGroup 6 0xf741bb84068c930ee47d9451387d63e9a288c64908790c067c88fb9076a168c7ce89e909e63ee41da85a31f3a0c047da89ff0b3a2812180cfb9076a0b4427984f509b60c047d98fc108120f1c2888b25163a2ae45268487019a39342ac8b2e8a233ee41da8fb686033ee41da82d10812143c2d18fb9076a0b447e384f309ea136c18087030e0a1a8c3328fba8817170c243879a86030f841ef8fb9076a168c7ce84f309ea136c7df83011492290c38284870842199424e878f0f4e3ebc2ac8a508603171c7dc82d100fe0ed47e383df0d160f841d0850f0b463e4427984f509b60c04047810f020a028c217840b0a2203343828ab304e610846c88db7044e317a288c48709ae1e643c887050cca1282205c68b156e033464f43018b8e3e747d4827504f619942058301090e1442180c6fb09ae1e6418085118ab23f12205c0bf022a102c381430183d20d643b087910ee6127421085130a221c0c1878ad505c20c027e4c67f0e2139362e28167087239340e9479b8e221e6c26b4fc787c610227e2cb2d15f22c6c55b8b2914920f4c2e1867f08721b1c06687130f3613627e1c14b07f93f061f08409021638a27dcc5e51f713efe33f89cc9f733ee41d98fbd8d6a1c0a7ddcb21165a2cd4243859d084212743c987a10a3e04bc1fe8a0c9f730ee42d187030e0a189437a86f100fe044c0fb8ec89f6f168c7dac6b30e053ece1678fb187be1022291c5230b293ebe2e184390d8e140429d4fad8b4a3ce27d5c6c70e1d3ea60d889aa9f4f034c7144fa5807201ea7d1c7ab0ff53e8631681f69f3f12342ca4f9d814e07127cdc04303e93e660ac86c106a13e5e31181f69f2b16943cb4f9387723e2a7c8c3dd06ee0ee42034f8f8b4a07127c6c05f1ca13e2e1ee8375080d234e39a874891a3234c06688d09f13188c01c81f89e5711bc79544638c42118a0dec03d02aa06cc0de85949bf7015c6fd4f87824a0bb27c2c5c90e3110a628a84289c0b01647024f838ea2096277cc5ff1df115163178544861b010c1864f818b9e37e27bfc69905d93df631780471d753dee021862d062a07ea7bcc4df132d3dde3d4853a9eeb01042174f738c5e011c21a4f718cc2091a7b7c5951edb049c2864545808e10ca2a0c5450a8216527b5c52d1cf13d3e0238f4e9e5f011479747cf80821f3a186c623061a07ea190c63f06413c7630d8f1c88e711cc32a46638912198a7b4c2e306a1119e0308f0c8643119c1904f679eca3c342f981fb03f20c1412e829307560cec1034f6584ca0c2c0fa4f638c9a082a7b0c25d075509be185826e9ebf014c03d4f5d890600e41aa4f5b8f421eca7acc62d03f53d5e17183e506a13d5605584be9ea700e40298f4e9ea3188c0fc426f84de07d27a7c6410c463aee771820b03f60a7c0fc41a380a2068c03a44c580aa110223dc03b08f601e225fc4bf0b0a131213fc12304fe3aea702c2a71c0914a61f383508a4b14a42924f4b8d5a183a131c2630cba3d2a72ec1231cb9141617585049e9b091430745318a6210d27a5c085048d3d261f084089e8f18ec72d47e98c2a0204016824f012a1fa42134e97892a3a5a7a2c26d05ad3d0e2d186fe9e830e6c0e24f3f866e061a78bc3ef15e717446fc4a418b4212ea30bc02d1e2d10a630b8428945b28b4520815f15e528b60b1816114593cf61cb83569e77162c2f34f39876e0ff279bc3e103a93cd602980789e67014c7044f318b96075a797c5310d193cb602a8e509e5701543f74f298c821952793c5d103b93c96245808c9e432ee42ca4e2b87ca38aa78ec497084d3c6e30e86549e2f125c74b4f098c4e10c2782c097003d3a3e1f38e298b9637e270dc051034a01da652c4c9098e3292704c29b1c0b191c10547f38c9a110a3f7c63f08851fb670a8f088fd706cc70447df88ee3c12107c1e3041d1f3e20b8f208f8f016478e47c5806a3c6a3ddc04f1e2d1ee626f8e8e839706c40e541d1836207420f6c5af1c51077e0ef81ec8857103c21547b786b638120e9c1b103a5073e0d881ce839b06c40e6478387d6386a389c6fb0e251c3e37d870e8e1b1bec38647118df61c423a6c7830e991d063c187408e6f1e0c39b47b58f8e1f123d2c7c70f491cfe3e3873e80031eec00047338f761cca3cac7df0f291e363ef878c8e6b1f7c39a47638fd61d8a3b9c7ef0ee51c8e3f787228f231fbc3c847758fe61dd23b5c7f30ed51cbe3f6872e8be31f3c2f8457f8f7215fa3d9c7b70afd1dd63d9857e8ee71ed42bf43958eea0e52391c7730729000639180009de706cc7794ecf8c8a10f22a1c1ad1d9d0c8620c8320867b078419e441d883a150a761c5c91d8539de20d8e769d1717147454e79882e39e2717c3df1c5d10fe02f843e9cd7105c7354f238c8239a26f4c1b31bd104b60db812c848f0794123420b83c6082a104c1e30411123620d848c837f06cc0df41c1836607020e3c1b3038d07f60f081fc83f707840fd41f783c207da0fcc1e103f1081e0f18206885f105c2174435882e10d2221c41908850bb60f382ec8a1b107428641f583c207d20ebc1b503ad07760da81dc83ab06d40ea4431882e10c2216c4170859399e02e8e669dcf07947734eed80b23bb2370c3e90dc1396620b8e589c4316b47104f21896610c278fc169003d3c7608380789e37043403a427f819e007a13cc2790736) (ReplayFast.packedGroup 6 0x1304077824f00ca0e741d4827b023e23ea31cc6f10b0e0e74383432189361fa2010c4730012002c1ce83a904f6164c2c683a30b0e0e9c2c88de516ba0aac42f8227046a08c431c8021177e2fcc1908be28c730e9c2c88b5b16d22d84190c6230c820d045bb40218b0e164c239858d0b2237941d483a316ba0aac42f8227046a08c45a584c3055e0084004800b073a09ec31c8ba10e42126c5f4832117c91c861278b6a8c7318e45f586151e06126c226868f8fb6395c21346398c72104412786570c822a145da8bdb0c461854781849b0c1e1f5442e868f0e412a1632083a70b22399c1a08a850c462dde30790790d412a162c684370b22153c5db8b871782126c29c8a849697002400583a70b22011c5dd8b4b1769217e1d483a316ba0aac2c3858d0b2616446f284730012002c1d38bc710be107c5bb8229044a2d445a48b4b8c8218841a0860f0de61a8242fcbc7167a093c1ce83a904f6164c0d985870986217c5a54bc7873a0ea413d847307462d7415785930b0e00ec01c84c3106e2f1c0848be9150d2f1e0dc81b507520e8c5ae80db055d29b628a82f914d92dde5bb804700762d0a5bbcb4b00722eda5aecb5d16ee2e225dec5bb20b52dde5bb8b5d2102089c114820b0c822d425bbcb7716ad2df60dc81b520fd2dde2c3859308e600ec261839d075209ec5ae8ba7106e00ec5be8bb70936297c1428b77175d2df601d822904222dac24d8beb1cc62f1a5b5c1b3136d2d765d385870b2606e40db87e5098611cc01c839d075209ec5b58b3d04362d741058641046a2da25b5c1b9036a093c5b5849b14be2ddc071882c96ef297c2c683a30416192c38e867f15112dae5a5821b178e082c3208b5f846a2faa42fc49b136d20de41b907d16d520de125824f177920b6416828705062f32416c5930b1a161c2c88b77050a2df223ac1b9036a038a239c39d075209ec2c981b70b0e06e44168bd716be20dc5d984750982130c20b801f03c62f0c30185fb042e11cc5ea4475976609440db81b910be126424d8bd317a2105c00f81e30bf62f0c2188475042a2d1a41bcb5f17ae164c0db81b30b0e06e40f087e5003e130c5e8849b106d219e0db81b9210520b6416839d075209ec0db81b910ce09341278b5b210707e40f085f9003d219e1ce83a904f606dc0dc886510ce007a430c3cd07f1217e0db81b910be218400f4be997d2126424a8b6297d32d9c24d8be8a10342041088227168942065d7821b16852f2e5e58229043a2eba5e5cbbb04222f22416c1b703722dac416801f03c22ef4125839d075209ec432482d873a0ea413d882d179642041088bbca10317e40fc507f82120362416c1b70372078c00f85f920fe2dac41681f9177920b60d9824b105941fe83f824d10cd41fe2fc907f049e219a83fc1f916b541f61268b5aa0f705840e64e938b520efc7494f7d8c9a01847be5079861e07da3bdc76d0ef541de32f8594a0eb07940f182a8a0a338cc01e903c82f705d40bd801e862b0c5482850738b363fd2838c2c500ce03fa6fec23b018a37f2837c3e70b9e05f40ec4b158b6a16e458a506d87ce05b40ea506b8b9e05bc0eb506989a6419e39487aca0cb173c0b781d89bfb0aec1ec867f1bf9418e1f3817903a9418606184e703a21d0c2ef505f8bbe03ec39bc7370f9141763158f2f086602bc0e3505b83a2096e3a185da84af096c1c482569bbb3774634844d1bc14166224845718a1415e2d586b320ab0f143814ffb8b623fea81ec5b12079414e09f831ca0930ebc15c9048a0a318b40fe504f8b62382a248c57d09221462826c3ed05631b4c2e68718855b0ac41d082aca0370ef480d504b856e412611d8258a08f156458f504587da1c6a821c7f70e1d41060548e32a07f168c77e503d878a0ff281dc3c51c6612d42065039819a19fc14750378152070281ac7950e9140ce2d187049bff19fc6ff8712a063192c104502f856e3fda816c50b025940ae1ef82d6a0530e042034fc58772168c7e28702a04f0e04800502587721c120e9c5c707b61b1c0e9502387b6171c388502187c6101a80fc3df059e100a80ec08f04a5406e09f81bea03318a40fc4df187be37c280bc69b0a19405634e8f86a0270ecc20341d382ce1c4c6f981d29c9f02fc7275011a00e0a3a807c37d080d403602e82069fef0ec4170835d03d60bec7fb825aa01718a40fb50098daa1c62803c74b0eb940161db8c5ea00704bc0df5001876e101a7ffc0a91c793ff67fb83029be30b3c6f84ffb878a1c127fcc3c503853fde3b187549fe71d4c3b08ff29feb121c2504ff384b20e4c17f4ff18c4a3b8275ec2031d793fbe1e7870e9fdb13cc7cf4feb8ff61ed47f4c4df0bad14fe7d1853e9fcf0ed47df4fd38b460f0c2e483e90e0a1c6438d866d1fa502660518099003d3f962c584c09fc7124428b4fe1897a3f7e31384329fbb0f0c7edc5a30e053f66243849c9faf1db43a34fd58c8e08227e6c3c11f993f4e32181569fa31fc438845078a0e04b27e7c2151b313f362d28f9c9f97029c0df827b04ea04f47e54e4b8b8a392a7e5c62903f53f161f185c9080e1ba438c4fc187c60ed42048fbf9c6616c413687049f630ed41658fb09f77029c7194fb9890e135a7dbc14506353ebe1c0807e9f531ed42eb4fa7815609ea725c0cd03a536de72584d69b230f741bb840298bf))) (q (q (ReplayFast.packedGroup 6 0x3dfa138c62904e207e2298c0450a61126602987de833b0144091819d030d11ce00987e2863f238409888ce861f184421340239746008c18f8bcd093211940108629000611cc0fd830f16cd126624c8bd5045e2eca24cc2350fd111ce2398237046a2f3a239cb6117a90d061b9837f03090c7e1a08b771682190437b8473063e2f0a239c21b043e2f3a1a0c34108ca0084001861d03f61bdc1ce83a70de20c6c78d85650ade20da232c03f16f90d065bb8341168e2d0c5bb822516c50d061a08bb30dee2d521a0c22b044e11ca011cba316ee0e741d38341093218a45ad8269008607dc18d86f108ca226c0114465978e2d445a282211691008e011849916b6000c1a08b771c12164c23286a90d222f7c11b8bf08d532f8c11b8bf28d23132c5bd823716f1164e1348b3c89330d040118b770932226c2c98b4f167e2d245df8b51178211ac2648b4c8b27008c5bb83410932226c2c98bc916f22f7c5e0846b09922f722c9c02316ee0d0424c889b0b2616342c3859104562edc6868bc108d63c845e98ca489332ebc5a18b4504262d221a0c02316ee126437b834089330e742c386290d210d061a0889b0e4a3824232849916ea132c3544725868201843928b4f169a132459f472596ea2ee426486a99a1a08bc5f8469184d21a42278c0e3022d09ae022826a88cb2d3c59f84cb16a50d065dd8bcb16a1008e011847d179a0d045bb8bb716d22f221a0cbc5004613c4232847d179a042c1ce85870c5209a477083410d2341e43814341970e08dc5cf402397a22f345e28111176a18a45ad82690086008c37b86f11695008e0fb82ef037206dc3f28023172a2e845bf8223046e11645c68b91068241e45d58ba90d2210a439286a8976b2ed45e64bd1979a000c5ad8bd7176b2f4437b8bb497af2f345e2800316b6042c23e846517762ee45e98499099e2dd65bd822f16e92f4e323829b1cb52ee65f7822f17712f365bb8b40978b2ddc5a08bc50c522d6c134804303ee0b741be839d074e0c6c3788b91046e2e825e3cbc717992f165e886f708fa2ed65e08baf976a08ac10f8bae976b2f1410a8bb497a32e241178ba097932f841178bb4976f08dc5db4bbb97a22f2410a8bba97a3088c1178bae979b2f841118bc497972d1410b8b42978f08dc10f8bc8977f08b411b8b42976f2d441158bba973f2dec5f784cf17e52e1e5bc8bdd099e2f8a5bec62904e607e25bbcb7d16ee19042418f1a96ef2e345b48b910432084c5bb4b7d96d22e445d0822d04662dde5c48b8f16db00e45ad4b698dea2d9e1ce85870e05009e0db81b9004d2d96321868896b709a480c44638c7e118a42fc62b10bd29fe0db81b903c6018400f489b8532226a536c5c703a123ee00180e2913706e40da805901c5219e6fb83f8905b01847b1477d8eae1df224ccbbf045e2fca135c1b7036609aa23ac6f50e050c7e1188bc480e7124c3ba40278bf217ec00f402180422e3c01381e103c62f2a013c8fb004e00e40398b8f04522e22013c073171e06e40db801f0bf2009c47d847f043a08a4119807b09322e245c68b9103f60dc477140739742008601388fb171e00841d4839d0746187424086550c76190424c82ab00722df413a882d07520e8c1558a63073a0e8c16184091559009e0108475004e191c77186470cb216341d18a6c804f2e7c47d847503c606dc0dc80270072007c20c8b86804f2e3c47d847516da219c2c9858703c6226c25e802107520e7413a8b65004e19345ad8a7f063e01cc72340278b26161c25e802694ff2fac1148bb6804f009c5b38497063e01cc53f844908aa2fba5b3cb7717c92d960db81b9003e17e4303867690cf09244338b6516cd219e01c886696cb2f1c78c8b6496b72d6c1148b68978f10dc013824b098e2efa5b3cb67049634325e0c6411e352db647d848316d92e1e5cf8b9b098e2e9a5b6c4750c823c6c0104b658b2616342c3859116ca092c790489b836e06e420b803b003d11d644d8b8f08ea2f2a44dcb9f037206dc3f285930b0e12f40f088fb0072007c5b68b8f16ae06e40db81e10072007c3f28b95092e112444d8b8d043a120c5d04b6d88322e6a013cb6d16c9008e0db81b9004e1f940114b6d898e2db25bbc4c717d92dbe356870296d71ab43504b638dee2d2247dc8fb08ea2e825b0c23117c1217e238885e8047008c0148b6296bf2e542268b9a96bb0ae447f4b55844e08c45da4b4b873a0e9c7cb886700860c6a59ec39d074e19047cb88671dc61ad40218a8586e60c6a013c02700462d6a536d0090d090c56021831491f72e3c11a8b4090bb189c42e485f8a5610b242ec4b11dc120de0db81b30086053a3eac6591d491c862fe86768c7306dc0da8549030512660db81b91dd511d61ce85870de21c0a239c6f7179d117e378831a804300845c7431f81e6125c47d402180422e8a153c08101d20252010c39d075209ec239802116820a9c01d8b950b0e164c01d84c3049e1c82153cb3d007600e401b883716b608a45b486f116aa2d6c5b1839d0b0e0e9c2c88b6f063e14cc536402196ae0084239839d075209ec31c849908be1f5411a8b7b08ea0a9c10d8bc88fab08d43ea8beb008e1fa61138bba8fab03bc226832088bf117c11a8bee88bf093c2c985870c8a391c22f84c316be1c8624d8a86893318e43908499046a2fc2390c5930b0e) (ReplayFast.packedGroup 6 0x23c85a8b2b0b5e04bc0e348d38cf202fc15640f781ee234c0e541f3828e07cc18e505d80ba0ab27ebd05d0e210cae7eb832a8e270c5c86181f88d6f1b1c38946af85c61adc3578bbe82f305e40b9801ea1a7017415450d187a62f72867c2c515253b8e15782a90c8e3b8a60bcc23182e085c60a50cd800603727b8c5ad0e050c461888b78811302247b85079a0f24322839c5b103663fec83986590179432e2d6840d0cd641ca7b0c1591ec1142e2858594a1930ebc1fd50c78e8e1cf40cb4f998b8e0f6c6fa87f11f3143168598a0aa0130fa480450c3862e18b418d4bc985c62f22860c3951bc942fe0cb90bd825e40f20f4c319075607a411c8254872b1d2c1ca4f0f863218a47874dff8b8637fa0cac7470e7a065285dc4210a2e15f424e50b983fe0d3a85bc23b04a542d61b28067032942562e7817d03b9423e1eb8df50eb2074414785b3211d192e325835094af0f5c1ec8a56985b30e4616822d187d346e84a8c1b1a36088c69f50b38d6a2de2858cb9f1a6d42be2e88e149b1313846c44311862240f27e7c4ff1ad12d3e28085c1169d362606280fa9aff0b2458b4c2f985e36247e78c4a985f30bc111822f1afd1e6e2e1879a96970f4c5a550ad842e346a855c4fb1a593af60b88ebca0e72cfc05e85d10c8641ca617cc2f042e30da854c6010c0e1a12853c3e1080d1af61dd86bd0ce21c02852c2bf157d428e2c5809d0119428611882350436368261dc21918751426850874685cf142436686af05cd318e2258c62869b0b8c1a650a18e7a066284fc1d900ae37e284ec3bb028e02b40df509b80ea310401b81be9a331fc444d42899a32325c1448d329d6b3ad40ea4c41806a01d261acc351881192e3258059041542660278eb499db058c67650198b820f6c44d81672031425e84b822b043e340a84bcc170426305284ad0950442087c61150959a3e08dc60b5093860e0eaa848c22d1a0507be1dd81ef028e0c5a847c6790e3542362869076a11701440c350319faa40c438b508980a63b8a772c3ed1dc9421e36a8b3e97af16ac5eb4c6d8b8e3a3261acc35042e31b2842c3c906c60fe2107c5d107de083a172c2e50631381e2e880bd167e07646fc86790d82056405f8e06a10716b4840c3bf1f7941fe1c483f49dcb1a0c3408ee49d9b1b547668702a0fb199412c507b8186387283cc77d209141ce70a8156874319bc383427d874209f2834c6790d821c727e4c5c31f9141860d381d8a0bb2f3c3fe505587f640ce3bb90299bea2f7280ec3cd17b940666f981ce9f332d9c7cc81ce9c9f408c7278a6c9fcb16047f2501184820eaa7fac3bb03e21adc18c4de58b8e379278fc16b1e3d3f0e02780788dbf02c436f4fbf8872355a7d5d01d038d387670e87489f3b139421c84d29f2f0f5c0e84b7381862dca7b1c1b705ca3832790c0d71e412f3606083d717993d8605f87249e9b17447014af38272051c00f448b89162fc2107c20f00b22bca79fcdf51d153bc62f98ef09e4f0e941cd83189e43035400f4f1d826e007a78cc1d91c32061a173c2e70d413c3e18c831b008607e2460c8c51182183a736c6d31cd93bae172801e9dcb0eec7068e2705ce183a752ce8b07ae404236fc5af038d1b7636f86dc9ce30aac73882ae9cf7389c7a683aa9ce700fc7a84e7180b23b8a726c1c507fa00f47584dfd81e231da6f2c0c103a132960b381ca943703140618a1a97e7219c7464bf183b237e402b80dc97df37dc1fa4bed87760c147b04beb808210d25f4c5d107de2cfc0ec8df90da6015c7874be5802a061a5f1c5af1ad212d40e24be189f635a25efc053040d2f7606185c503a12f6e59f8b6501791c762e883ef0e392f5e0a581c697ab1a0c30746dd8dba183a5bac5ab16e92f462708ff4979f1e041fc4bcd8b8207425e5c3c1016238925e4c3e707552f1e3a6857e96fb0ef45be4bc582ce17040e74bc386da0e125dfc60f0db208141a742db84f209f411e82da8db31b3c36c860e8a530b8c2944bbb877a0ff25dcc09120e12ede1e98e4c950b1bec73944918aee1242326c5b720c1119e32684668d731ae45424b618c562d825dac3e1168d2ece2da8e1096bb0b045ae4baf877240a25d4c4df20e52e8e2e18dfc8643170483d40e981d20c825cfc3c31f7d00ae0158f1c96d304a479f4b678b8e2da244dc3d516cd18e61df889a80bf017c31c4b8d87724082214c03108512e1e1e08f9c96fb16ac7e1426f807e09ba2a3c4190a8d1e0e1f08e2883db06cc0f646a9836a1e0a2c9c6290d510c2618485928a6318ac2984a7f883229fa5bdc3b920652de62d890548fe701843f9433d808e0cf25bbc3e120c92dd61fe81c501060522542c2e302962a125b4c3db0e1d05160a286bf06352d9e2df8faa831317240c44b63875e0b1c1fa4b61885a16bc82e43298b8e37d43f881cf06521c3a5aac71f0b72176a5a9c0a720352d460af8de6969f39ec0e74b4d86c20e125a5c1d111a603f25a4c5c102c2073a5a3c2d108112d162ed8b439ce21c3a59fc5d107de1c622bfc4870b3a15fa59ec16d07ce0d3244dc6b50e0120de1dc83e120511fa62d781c48fcb19d420647e38b8a1c6438a83c70cf236dc0e847df8da23b92392c3ef1e4d0c961c983c907ea0c9414546a9807e09cc0fe43338c4a1f52198c33307160cc2348c5bd0a0241a429e4593824a)) (q (ReplayFast.packedGroup 6 0x2f5a5e4c1b5179109ce139905295e72bcc1fe4c37987230da6ccc59b0b322c2255ac59b0b322ad24d7cd99136a0b044d74d99858e0aec4e249298b3616644944d958b623932625c621086530fe2cd859913f52d162dc8b4481e703cc6254c39a14230fc10e8233187130fe8508c3f04323152052c0a5003d242e4828bc51215149e8568d068a47149c2914d8d807a3c725f5c627085903c63138bea81cf03c46c68c7d01ce30826c6c0eb01da2fd26c1c0551b0300e403c4c6f8e86073a078cc9b18de03c45fc425b8b76096c0e749a581222692619c5b50bb530b66198d831b02085c1178c2c9b0730cc11b82211859360661882231b0130ce6198d83042608ac6164d839b42085462a4c339b1a360c10f8c3281e703cc63e80ef184103ce07980f517e9312e6968dfd183130de6258d951b3208dc61b4c4ba282312c1108c42a283088c10f8dae91f317fc286434d80ae01641a648f791ee23e2775c3bd036629767138eeb0755241e14382831a4123e647c8a5d058a241a47bc2c911ed1fa605487e8a26316ec1e685dd0e860742897c86703a1443e1eb8bbca213160c096505b8b760f3482d48f7857a0b0c47b51038b6a14ea5f2c00d17c923e615f82b711f1393e3f88df5047a0b341f28e4ea1fb16ac5c34155801e000c0aa50a587de429284ac5a921292d1e1f183b5168d408615b9020a1af06d487681dc9fe32de47f88ffaa18b189433b502184760a327cdc36b132d35fe2c390fd0045067e0cf8f48865b1db41964d278d461c0a07bd0c521ae03dc6bf8d269927059c6494d27962e29546938ae482e305c41018352832b40cc5b140f7832a0f8c50583b701ee102219ecec71f3606fa07bc2b5067a408450583b721ae0e0407b502186ee0cf230ec61d0c4a1be234cd10f0d3112ee2d581c4867b065450583b72041036688e80d90c1d07f619e81fd0c5212ea876c1290755435e0ca8a0b219f0fbc0d983c51c4e41ca74cc0ad027a06fa34ec3ef210e0ac40c34349a22e1a72094c34902510d0e1e490ec833f2cfc1db90a707de17440ec8343213e3c5c05e81b302520eac044825f037e0ac40cf46ed8dda3a62866c005219911ce002800301b50366239801901b1432e33886b10e0142960da8e272195402e3359102825304a434ec69d05d93e862e180c522113e667da91289d7340f409a912f20d937962d7813d22611f2e3e5889a832b065459d4d27875a0f341b390d68dbf0f0436f4195a18a065457242fd973e3d220cac2fd032a0b2450587e5173e3ae235bc3d50d6d2d2e1ec8de489870ed462f419585fa2c5c50584c31f320bf41da8f4914aa3ed489a8b3316060d740ca83811a4d06561ae8997169604c40ca4f99973e0bf2261cfb121490bf686282fd15c90e561f28f9887273e848058ec7067a3e6c26142fd872a0eb41e790cf152607ac1b383f50ef21d4c3b08a0b16f23fec351866505fa0e4c12a513f83d6345a815d02b080d44f60f58a92a27708ac07f51399f42402c38046ab811e38ca1cad0c5072a2b920cac3d50b8e057c0ca81ce8b1f07ac68243959416433c58b8a9303d60ec48028b0305c20d741ca8b791ff61a8c33282fd0ebe1d946fa87570b1e095c0488b2a8b1f0f7c1db90c501ca40041c086ab169629542c781ed03ea30521cac0e505ae3d241ca513789f6343289ac3b91b2144ce1dc8fb485ff0eb417f5131815e0702897d0511e4144b613682d88917162c245512b8262384a391c23b07621c8a7a4c3b71e91442633f910894af1d143b082fe9437174c2ca43958df643145498abf14362b9452a83b10476295c2d381b1072944a681e905102a5449e2ae84fe8fcb0f0c3f24eb981ca13ec75c8d2c8d331a645ea4b6f87862dba892c35b17dd448e1e183aaa24304ac2ca50ed86b643b288fc4fb1935447600b801101b1446e33686710db944667bf9117802a003c06e511586be0cba889cdf521ed3d661e186751eb23882868c3db21a1444617082fc9faf0f3c7eb510f8c160074176510d9bea1fc472746b78b7e1ada885c6b31c413ed62d48fb4a213121c27084d6a20f058c759510585d20d42877d0ef0eed440e3ef90fb8b5a43ea880c4fb18f90aae1cd82aaa1ff030c19050fd8cca409287dc66f0d621bfa7a5c5ad081a1c0c335866f1e95425635986fe85430f9c84a408985420222759c3d50d8e3acc44d50f98e7e1d9a59ec2e11605192e836816d0c962cf287bc3db17b943d610182a8a1e70ba41d550f18c4607ea877cdf50b4d3e666fa87f11f320e9472750ed8f6e1dec1fa50eb87920fe2727c3db1c9d2f161e98bc4a1d31d8c3a34075800e003c03a4f5984f609dc01f8f58816b005c00480b4a15b42b469f50e7807e00f418b4311877e0c4420346ab932e31b459d46a7877e403a2f4c6ab0bd21a9a872c3df175d09561d7825497ab1a045ea40f781ee2c0a871c003029d43861df8f0f0e0d1c4e74887129d5f0c6c021831885570abc15580591d5d437e0068003016d43767878700a1b7171c1ed81cea1b30efc35f85a90e0d29b61ed83288b4f0f6c536458f87d64362261c5a70986163c29950d9a136035c02881d4a1af40cc1fa50d58e2600e418b50d187f237dc63640f7932e2d2c07b4f258486027c79250b587920fd25a5c067132d03de52a83d302be43442e280c30e8e2d2c07b873d09c2) (ReplayFast.packedGroup 6 0x36e00583b51b22036c30083df047a39c25b4c5b92355002e005884491430b3c89a400b8c0e17e42d891c10b6240948cd800a8d1f0f6c5a444bf986a08541178da4897b46b468b441b96d20eaa20cd02b00fd00660d886fb07b64302009c3e30e2d002e005856f0979002e347841b0832002c00c80b3002612f220cc68f1ffe211220bc0bf20bd004e20c8013082e2de462086f1090912f645086010bf219547cc441b8836105c25e8c3b097d1a3e30385f90cee3fec42246158c2a1a3a3cdc3d90cfe03143cd4c59889e116c62c4e45a3161bd48c583b916f61804009800b00fe101c1ef83dd1c8a2d6c2b6856b234e1bc461650af815612f2854c6f5231535061f98d409c2b034c150437586ea38ba6d0c71f1b4137865f7890a9b2f362c6c9821d1b092d7e1ea8a84909b034c8cc4817879e0b1c83c40dba152476c06d84db207e42a206dc0db21522d7c2d1884d073a1c1206dd0a901b630ec40188169877181c2fc85ad0ced2dce1e583fa96bf476c854484d8b46365a40bc8c50b92378206dd0a923b642a430386010d12036c166884d102e13d42f2810f11422d7c6cb4817847a0fb4166884d102e0aa42e48fb10e32047444a8f131a7a30ec1f98d2c909b172400980210b46385240bc1051099036e0098019102e168c85780db215e365c5b98858909b0404426856b11412d7e20c841716bd3a861658ea09163205c27688b088070edc20151db90062312436c86d102d47660698f16a32b242c6fb88609f33465420c84171a96355c2258d628ddb1bb403f48039006007600e884521660f147cc48bd87c62eba401c8030ade157c2ea8419232213dc6ab91d91179465e20b91971aa9378670a83a3073a1c64373870299570f8c813480390064104422480390063efc65583ef0ba215bc2ea84fd03b206946f04c5b88a6316a6f0c8171142139c21c8de09f7f1bac59f4cab8abe22f2426c419082e355c6a5844d1841200e00c801301b615bc2ea84fd0abe106445e8cab10063efc4264cab8ade175427e856f102e106406184e71956476621c88a09bc3106420b8dd718c637828ebc7950f8547568e5890aa3a704c42cc8e129d0b3a141fc50af836a42ba5afcb5f168147461f782b0a39f472c74551cd826218628e5c7430bb147267458487019a137c6db51a99e2e46a405e414d829a14ca8e3c1eb0586361a8e2c06d03353a9611d80cd1d49470e1af8c90a38319dc8124bc78b8a06c42808bc7121546fe2d780a9038d46f61f79064a06f16bc81b51bb877e0c6a8dccd3b1836114c69f51b7889a308a8dacc1b1a72113469d4e378836105c33a80ab1c6d46ce1f78bf0a3630f848075197883235848cb844b1ae146be1ec8fd0a35b30ac10a8d24a35713b42ee517d8b7245f28d4c0d30d1138d61658e3490db2164060886ca34f004c005807a9f030f847c051a586f630e2750c3df1d41468e1f98d2aa34334e41f98d28a33f0fac832519d8b020ff20efc8950e3e2332019c03303bd466e25a8e32897316ec1e984b8a3330fac6fc5197888e18042fc8654a32b106420b91951a92113c6a65195889211546ac4c6388b2318a61dcc3b1ad1464e1d98408a323137c458480389ce200a6cbc5c91c2930ee5d685e30bca38523c5cc3b1b2d10ae28a842a8677185c22a878a866b0cec19a473b8cb2197415747218be61c8217bc51508520bdc39d518f8d7e3eda213c615084d46362648ca0a317168c8c04a7f808e29fc7be5189835a01ea6c1c4690226360a8c3c78b084f00b4213407580ea054a266c4cd0ee946161f98b18a307044c03e4f8d8cfe2c82758c1031d61109e24d84268a9315247c6518187721c0a6c0c0531b0145fe2f28540a2fb1c7c7f7517b8cae09443345179982e08bc1118d02a2ef0f342dd8e88a2eb030c27391309f7b0efc2d18fbca2e70f8c38c4e398b960f840ec461982be3a341af90c683bf186c71c402f805e18640ef51718426366a8b7c04f00ed39ce1338e728fbb120432a468f893600b43478f028bd31f742f4516d9f523fba8b5c1630f6d45a638f8ae6a27b44f45725167842630f225dc3b7097545968b2892709d224aa8b2c4ef09da2c6a7cdcf9b15c92d0e2dc8b429c7338e4215420b80a6082a871c00f21c5458e1dc8700a2c316642da915f9c263c2e78585d8a2bb057c1e9825aa20f0b8488350efa1de0e127dbc2e306e23eda8adc3eb0ba23c5c0ec81691e41450635a9140a01742548058b3ea2b33a142ef515787da1c5a35dc63f0879198e33586628cdf19bc35d8706a2ab03346db515380b2398a8a8c3d9168941ce1e29072a1970f0c8654ca587a632928a7c3b7214d3f261ec8fc88d730ef435c4bb5876a2ed213dc3a9004619941ce827a9fe70ec47f94fcb87823f2a13fc05704fd45361ea8a9e9fa316e47e885daa2970f3c1e583c91549452618c8f2f062d22962cd85991149451e1cb83509b5315bc2af84429b3b003400180ba987730ec6ce821b189d30ee1188c3a9b2f31146cb821f1b5145162dc85bb0b6a294a485c3cd169123b648588ec9f2f03047cb44b998de1772078c4b901e1450e2dc8e88a2830efc3834fa99f521fea5a1cb430bb93f467e887bca15b0b041638a64a1430e7c1cb8318a0a70f3c7444f1d802a001c05b4eab824e053a6fec5b10e0d36861e78a8498730ecc7554bd7877a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c26f915ea097021448e80a915f2182c8f28ffa810b08e45778a79075e0ff43058b03079a0b1c0428b050e3e4152042c3ed010a2be44418f4b1ffb1b447c1c68322ad0216072803d0366123c05b808507560c245bc4c2d954630b458283ed235930b63058b031bd62be42cd8b87123a08e4577871f22e9241e1f5800a8eab167485d460b8ada260c305891d0ad62bd4034823915de15847de8b7920a22b1c89486f506d2003c03b8c1a8e870ae474e460b8ada260c7e6823915de0f147198ffb16f2415c3f480f10e422bf457c86f50d6a15642b58ac715fe2bd421e83690872182a18ac59904bf43dc3a183fe84730c545818fbd16f216c41db831516060ff4184812f1f2a023c3518ffb0cca06cc5638755080e10241d5825f06b20ad411c8a79076209640f58ffc8eab2de43aa87638dea01fa3aac3df1ff60c545818f950b2610045cf82d7062a2c0c5cf8f9516f23fec7ff810d0e421bc41048c2c862b2de43518ffb0cca16c41db903d1c6604bc0478907123a3ffc7d98fbb0e422a8c53c831521022b1c10483b103d6412c3aa876306060d6403f810d212d241e719808f1ff619942d891ed1466241c4c18e0b158e2ebc7d783df056a2e7c5518a790476423c1d88f82920f47b45198e33011e40f409785bb16f21a8c7fd86650b620edc4838b0507c62e347e08409062247dc1ac8a79056a2b1c7f98744920f47b451985bb076e3ed457e859909ce241c2ec51f7910643fc7cb8aff1546173482291f582ae1c628f9c7bf0f2238cc0478e719ce23fea8f3c3b70b4a3e3c8f383fca3db47b48a751f19bf2427c5ba51ef8b6a444a8f6c6f516f147ae1db8fb2a3d3422c0038e1a96c708ec1eb828b15de3a2c1d787451bea1d4c3bb825304262d8a8f3ce3901061e0a847cdf51696030458283e3211d43466f58af897972bf42cc83ff0f921e045e58deb14f12f2e5e583850b3243444c1836921662b1a868c3af1796220c2db917509ce28cc74483cf0796379458290d115452f2e15a82c1058e2a8c53c86751795384e38f886c8f43384c3d08b48a3571c7c8d548cd8e3e2c14441907314663fec33291ad0fca0fb457c8aa31d1623343a251e58cca2c0c2cd85b709be17743df88cd8f221aac5d44275847a09d2442c23d110a0b3413ac2a91c4a233413a51e38b9245ca8f0cb05079e2c0c38f859b09da477e33f8a848017172c714800b03b143162d88ffb16f2464486251dd8df62f1a8edc3cd218f431c0e751ad87861f9457c90cb235a19b47fd89e8a38317242d1871902ae1c6a8d6c88323360ac43ef86ad15fe1c6438b85c10b9219e45ea8b0323922a8a8aad1551d1546ae1e78b44a34f05845a747a18f421d1a406c0f7101925de1798976a3371c0c2c085870e32389c3ef51998c66184422586508107020c01e800aa32f37e41cb81c4a1bb0efc35a90dc977f17f41b982e30bfe17cc5df51958b46172c1e283fd1f1e414471481d90106002a8c8c3c316de432c382866d0c1d055e32187050cb2055a0c4c6d50311456e02d8e50a2371964322860e81db359c65080ed1851444e2cc85da9c330fbc70c50f58b4213cc2f34c6f8b7631bc2ec429b8c8e0a6c19a8208a1cf010407884350c561c1a6fdc65b010e1232005c00b1bf5402e005900aa1a3002c8ad4af380162bca52ec00b14b93bae0058eea9b1b002c6c650c18016446a0bcc00b02f13c7e0058f1e9e97002c7a54eb980163ae2357c00b0d5d2f560058bd49e43002c7904ee580163b9273dc00b1cf51b7600586dc96eb002c5ba47df80161f7a3eac00b0fa90cce0058332977f002c5df46d980161b620bdc00b02f5052600581488133002c04c4fd380163f4a13fc00b04fd3ab60058eac82af002c0ab460f8016183a00fc00b003d429e2e686d30e293f0e0848fc29cbb14b40d08e5ca0c315840a844c19fbe1304217505b807610ba7e8c35b21d501e616680789f330d8c8684f0580a63c024bbc18f12e625440b389769da3014c8c44e45957a19fc59c4e379f1a2aca6f9c1271c320e5c1fe43ff89ce0ffa1d2c36923290d3600583e5047a0b8c14f8f63037209ec873801f069a43d212bc3a507360c5a052c1eb04ad026e005809b0149337600580a11e0932d666e8c1b031a32d2466c00b0c521f52462c0071da121c62718b1a908b0d9c161838490073f246f98e8a872b0ad41ac83948e1f0b241c2460b884237020efc2c7219100762738e888017211446688c51006002c38781df003a40f40d5904f232e21c430583671a8d1e4e069906c8e1f15bc00e470d8f421e4a266c5bf0df614042cc85d70f7a1fc43d3870f0e1a14ec1c784cc920f444c3de48cd8ada0072458c6c1176522563de87f11f91221611e82cd055d21b61d6836907f10a1e82d8ec5050e3f4242cc5cf1099209e2e487148c17002c44a4607984234f40c98cba8c03131c6b340d9817e241a005c6012182002c06c82d11c8a231442c85bb0c0e182c4668faf226a209c44291cb18d9182e0058b4701b1181e06c800b0b2e2e1c422460181b2002c72288c51c6e46422fcd061214d036e2e88e7c81b33e6472288c52182181c30085f90c1622c406d80d909f621b464d40db81b6002a860c00b05fa211282fc7bf205716dc2ec4f998fca002a06dc2cb01b539c63328ba8920f241c1444c41814e09d261dc15f0971) (ReplayFast.packedGroup 6 0x21c2542c3b3236110ae018842a93d3115463148d386be441a460d055232919be2418f0485f316b4337402f85f200ba456c08513d1220e2568dfa88d311a4751469987a2381a1c3d09f1e310c961c3832483cf079c34c46af87ca1aba43dc3cb20f121de1de8af286870eb41a1486f8b7a3e72409c3d91bfd05161bf8144901b0ee41f186dfa3ea39f216dc3c51c4219d405886df1ef60b6a376c3c517c63fea344c1410dbd1a1e1e681de88870f8c15844019d0a176a14ecf3f0f790a261e186751f4d078615a81e0850b0fb41d541e5878231020f1c6090c0607840f1829d0d11078e0088d7881b303641448c9f050a32520f0c01103c607846928d17042234da071c1e317fe038c6cd82171b7d038e10882291b49005e1dc801103ca079c00b8bad0755005e05986490c12180c1f1868707ba21ac4648883040200440f1867f1b4d004605986090c06078c0f0801111221924435801707c60f744648687110608046908d030e16348c37681e705a2100443290dd03d621da00bc01111220ee40f281e71afe0eaa008c6090c0617ec306801100130024460401187e23e5c059844310aa078c008801710263b2c441880d10d6038c06682011929204e30486030d1220361f690551081110e3048603235102d61e69125178902ce409800910de210482a844301660fbc8b840b381ca00244208e33101a023c82a886f10f60fb40598deb222a45d2059c0e510de210471980b320aa21ec1f6912d223a362c05a8c9690f7110c437800922e1110e2218bfc90670d6c17082fe888720cc4209055078e078c43d82b50582110c4358deb07da0fac88a88ad119221542cd913111a62a128d6ce1f1a4521ee42083c509ce21ea8bcc3c90b6e3a22858c6b51c412ff6437889090670024419486f908241541ef886f10d521ee71980e50c1217ec05990b117c619da437cbfd1082415407283df223a182430183e30d0e0ee40f188550182325464f8285051210045cf841881673fec05943298b7617743e487810f7a3a241c283ad10f60ca443751759122215443582c121a145c607b8f979f2e224205ac0b510a9450e1e7871f2285457e2868f9ea277148420e40099f7a00225fec1b517f9205e1d68816a22b13b445650d19812030470e4d118dde1b9c18e4c818b960762127cd111902093c639824d18ed42ee2dd8e8ca12f0ae41fa4e27836a389a847c5a711a6408a83dc1590a7941ce2dc87109fdb1bbc59f4f978e3e2322713c3ef1c4d36c61e58e869b2f16c40e04d8b9122110c4094c1783c607846c591711b61074e33f80cd03a530262dd8f9697ff078c0f08d9697fb0f841dc8e269067182430185fb0c1a230206ec1d907d60372417cd511a92133c64c481b8ad613e236ed179182e347c10a8d0e88870b1c43240b590260304435401b8d8e1b72004c56d104615b42b085590ad602d440d88330bf60024219860d003614340a985a32252110c098882e8887004430184430c12005c65b8cb916fe112465d85e31fd920e62e0816123b520ce00d91291065206e2b0856b003615b489488330ada006c2b091290ad600240088077016a180c2ac84430bf610cc0a9881b03c220bc09888391972113465b4839980630045fe844b180e1bdc3788bff05ea302205ac5610ada006c89488388167002400b80b30fca02d282ac1b3078a389a0cac3cd0329038615d80e09a23093c688824b1a61093e128824f1a091b761709114855f1b74732427587ca08f415781b307820eac17482eb04ea0274056801ea0a7138c493504b812226fa7d4c4e711ad3de62ea8f79131d33ce7d48c1119e6064c6594fa99f5230140c88cc89f53063c0c68c528fab0abc3ea82a8985b0f842e5909f1c721e0c0da83b916f61f5c2038ee70835219e43381ce8afb127c2be851896c7172c87a466387d638a2122c2450cc502160428e3295fb2f74273907a919b13bc2ef48178b3613b48bb460b82c2096a20bcfa91f9108e61f580d303a902160428a3316c6182c581823915de205c55185b715fa233453c83af082e02a48ec8af9160a166c26f9052882f08e457788cd14f22bf43058b03010a28cc5b1808f123a139c20b8b0517970f3c8ac90c8882f139c20b8f1696c7182c581823915de220c38f90731609233657e808f0c162c0c11c8aef014e37ac48e8af909f6139c2cd8d2d119a0ffc13387c30f92343439a878122761c3a57ec0851466205c55183eb011e182c581823915de06cc57e891d058e29e41e08deb047a233457c859b07fe0eac3df8791175219942d8903d06121c1a57ec23915de029c1618a78902f08e4577881705820ae448e80a714f1205e3058b03102e2be42cd823915de0f2c57e891d014e29e41d78b63160a1c7c2dc84df1d112d8e0428a330c162c0c78b81050206137c6964afd902e2be40428a3311062bf42e883ef1e2e0764041903c95fb182c11c91e115dd205e14080851466023c3058b0304722bbc0548deb013e247453c8afd160a1c7c40b8665078a39fc5e54afd8ba246ca042c08f0c162c0c11c8aef0b76021457e891d058203047cb87490e6a1d6c07d8b6309da434453c4afd810a08e4577808f014e29e47fd866520923cfc3a840858b620f14551860b160616ec11c8aef07fa04bc6168085123a02a457c859b20961c7c58283ed05623ed45bc8aff15fa)) (q (ReplayFast.packedGroup 6 0x35dc023846d1abd011e01484c708fe359a019c029005635bc0198d230446085c1108c291a2a351401c81ad08da11fc3dd8046806700a40128d53005635bc308804b0066012468a822f1852014c0d687c508fe321419d8d66806700a402580251aa600ac6b78611175600cc7048d770c623d9c01f91871909012e0158d6f1a8a340c6bc4033805635bc5d5800d000601640298061194230a46af82371a8a3d94019825d053500ce7b281f503f20c142f985f5052608241238334805300946a9802b1ade18445d58033185200a411a8237044608bc69a8d451a463454024804b1ace01e46ba86510fa21e141878427091e321401f82670222437c7b340798c5209a45ad81f7000a000c18583051e1a0a4c2fe8247066a081a025c0791abe00ac6b782351a6a01240128d530052184419d9199190a1f4402587851d2e35d203cc02b1ade08dc6a282351a6a01241178d150446348c0128d530c222eac233826f06763212025c02b1ade08bc2328d14809300ac0998d6e806701e46af802b1ade00cc68a8229045a012c69a403380f2357c0198d2300a600ac6b78039009214ac69a40499b0200e43e38048812708a429580391a2901e6019847a80df0ba48164033805635bc0198d15007208846a2806f1abe01548c4406f805635bc10e8d350442012e6a28edb1dd201260898498806700ac10b8d6e8063181433b402f834a47a2015c02b1a4600bc68a86f704263512017c6f7005e30a47ae8ce90092330409080251aa600c40198d45031e0bdc6bf4049805e30a47ae8ce909063e24019802b1a460c340d48d4506a601f4193897d06da086457482d11a69010e273892e8067111c0178c290066345401c80431abe015431f8da900f5010e0178c290066345401c8623088e00946a984491ace3c1c7e1821080671bdc6a2802b0426348a017cd8b0056087c691402b805e00ac61486410dee35141158d1508fa39a2017cd670056012c0198d45185208c40218cc1004a354c0158c291ace115c02580331a8a08ac68a802f00623bb47398ca1190a0124040849700de1cb439780928097359c61480f501da3bb469a4033805630a47338ce9009600946a98457005e010c660803100de1cb43c2842900f100be0158c29008633040c9818d1a8a399c674402b804a354c0218cc1006219045d58f532112345414b8c85060e3284040802f1ace125c07580331a6a3ccc6bb802b012a09446ba8bc108de086a015c4970c361ccc39887db0f0e45ec0158d75088e2f02019c2b5023608942a18d44805f00946a984811e3635d424d8251006600bc69a4033890200946a991830fba0de430f8d451af60bcc28a8032805f09440128d53093600c415387330e9e1bc40178d7a860f0a5c64280251aa62eac7a98d150c36014c320804319823bb47028d351aee0c1c6b384811e3635d424d8f030fb6395c378842b1af50c1e2638306852f00d414b810109063cd214bcca1006a014c14b83078882357a14bc053090646245d58f531a2a35141128d35099e3ccc6bb421184223282118c2311a6901e63798d7a80871bdc021866f18523514320822b1cd23452021c04308d6357a021c04322a601e2021c66f1852010c6a2407988fa1262021cbab045608c468a8d3500863d448788297060e3832023cd67231a357a012c047004a11e46144025804a01e476e8d6e80f3088c69180791abe17a46b3846300b246322f4c471008d118e23182351a69118e2318e091aed118e03c8d5f008e11c4300407988c2011e01280450a5a39e487d8432804b00946b784631a6a011c6a285e9046e08b41108c291a2a348c01d8ed317c618bc2a281f903f6014c13280791f6e2f7a2f4c0471a8a00946b784791af104ce31985e91abd011e2318d35175604cc69186131a2a011c3178f651efa3d9c0fc8d5f00b20974650829b85360842309c1331a46184c6148025045e35ba309c03b08f23b42099c0251ade387c02384631a6a00946b78223185211e477481ad00f6460c6508055026517a631a86311a4635dc0308e08893346346b3447b9c86348a231c0251ade126468a804708f6118c650804f08f214ae11985e888f711ec614446388c6345424cc025045235ba231c62f008e2eac23d8c290932014c53f84631d7512660128d6f043a348a23dc025046a35ba231cd5f0c8e0842012c02508ee32843108f0708c635dc10dc4cf1abd08462678d768267357c2648d66804b330423d8057009e01646748c291a46063409080250422345410d8d35000643c41778f5104922d6c6ba84771dae151472c8bad1af6143c2478d770c2604cc77787af0e7111ee23d8d15008e11dc2a28e590a5635ec24c8d3517563d3c6918219043630a42f4d1891a891266247850f16b62eb47a890f11aea35dc12482ef0c26195c33485e90fb111ee1088d231dda34d424c8227185108461088d351b36013c083847a9b3708546144d8b8dee35126bfc6f11af535e611b8c289a073ccc64acd7708da11fc3008d5e98c71b3c17583509883000c7284bff878a37f2257c431086612bc25285210b292ff60038003030d2f8e01c8f5e975b18ec734409987ca0b3483a83e5047a0aa410183c3175a02640db90f2975b0f0c1f2823d04f6221673088848d5f0dcc357487b857221ea5a9cb531f952bce2e88e18874b0eb41d2487189be) (ReplayFast.packedGroup 6 0x370437b8dd888d711b42358c5c8c1311742b845bd86e6118a295c45d081e10445cc852b172500461f080111e7115ce047849f0f223c52269c71f07f1067e542819e8903120426988428a5711842b844e588ba230a198c2010661134e46590cf10ad120622e8415082606c42f485c102c212043d887270e9a073c1c887b30b32167441f888d11563ffc23ec0f7101d1176304855908ba11f445f883d0933478c1f1849c88fb117423e86090c5e15ac20884130932228c423852b0b4a3e5479c83b7011e04bc25f88b30fd220640618bb70d22221c0b08f8b105112fe20784150826186a24cc47d0932182224ec6ef2001126674185bd23c5117627285bf0df6126424e845d097e07242b68630897f15ac41a8609082620ac25f878316c61eb405f87ff0e5221ba22ec49d0b42126427285bf08fa1824317856b081e10541128f391ffe04bc269884b1002191c28c881f08ba1e8a269c609093a168479c812f09321394317840f082a06c4319879d0a31127624c849c897f182420a8411105641ec71c449d89ca11f4304918b0d462dec33285bf0c5e103c20a84110826145c3ce87a30f4e18cc3ca853d036212740ac8e39109d1266317859d09ca16fc23e86090822104c24c879d0f12134c05f87831086215c4578fff097d126631784990c1113962ac88ba88fb210c304918b0d46136c27285970bce172c317859d0ae615642b5840f1e7204bc23e879d0f4e1834454884f090218d2306d0410c1a227a272c4db0ab215ac272889d0cd2228c32b856b0b4a20d2334cfc50c11139626d85a31dfa232c26d85a30cae1392323c6090c5e103c20a84111e720edc0978f8b0c8d195e37d85e70b9616cc304862f081e1054208856d0c623ce41db812f18be191e28c879d0f4e18cc29d81b10d8e2122318c82b103a06c431844e58c12156427284dd101622a47ff883c8c6b15b441045bd8cf21b042de4633882a104c37d85bf0ee918c60b085428b7b105420884130b7a1344833853a8883105420884408c5f158445b436f87ba0dbc809461b8b3a185624f870d0a3112fe2e284be8c270cec42f86fe8c23408c26585a68c1318244494543882a10442a1460fa07640fa306c4e5102918262b68843104a18042ac88bb0bd2215a22ec78d08b9091e1e08de9013a0ff40568246888311047bb460387de3b641c38be51ced1176207841100d21172300c5a50b9615842b68e33207a41447de81531ff6220c19445fb9eb614622f4c5c109021a54485455787da08d22a1c4410f5214f2295c85b044a211a0d3c3b907c238e420381a70aae30b228fc3c5046914763328bfe8a2b22dc0a58878898f436c0e783cd112d12fe208841309a6030c40a44b19112201482088308933103c8c586a308fa04bc7d6884289070fa411a4481882a10440b0853c88ff019c1b5819a88fb14742ba851e88f70efc35a8ecc88df03140618a1c88cf16dc3bb877f0f121ed426b85770bb111962ef873720e1118e17191ba861f0c3c2bb879a8883104c20a8772885734e469f844b1a7510a62d186f50dde1c0c1cb8f84884f016c3f7434d8b461c1a046c2191e82023219dc4b117d50ca60d98df30b290c3e1ec84e723bd0c362cd8b6886170f146ca43078cca3fea182c3af22850a4e1f183b90b5a0a4a17bc37d22660542157c10d04860232153cfbb20821c847fd429b81a60ab214bc9d5128a04c44fb402b8c4a196c05a4009801200aa149c0090dbd09fe004880c81070024041427580120aba138c0092235055e004815684df00248c8426780124312123c009120d002e004800a846b00248e04233801209d2118c009177d08b600491f0844b00248f3421b80120d3210cc00919b9026e004809a842f00248054211801221da106c0091b19082600490c082f300240bc41f980123c7a0f1c0091e9507860048eb883530024357417b80122f520a4c0091e4104ce0048b74824300243ef411b80121b6207ac00902f503b6004814881d300247e940e3801209fa05ac0090c1d007e004801e816706fc0e08397002316040ec40098022078400440938cfe3a92004c00901c61bdc60b4017877a1fa2004c0170c12180c2fd860d001221042db8891002202cc15a9055078a16c41e3809310aa02d443582cd07da0f9443288c9115a0ebc7cc836110463f5c8778e0b1ff2132c82088a5065102d60599055078a024c42a83c70b62224400882b51d1637d43bb90c9170e2192049ce2707d6078c464867f10d501e61008cee80c30eb405a40598746163438d404b8dd612fc61a8d850446364a024c41d0b2900ae1dc8f4a805316b43834025804a354c0158d6f0052111c225845508b2357c6b38c29009234d47218d83235901260158d6f004a354c01484591852112c6af8055088e024a023cf1d225100ce8ce81d8805300cc6ba8047005230a2023c0491a4600ac6b78bab046a08dc1178d351a8a01e468a4029806635d40148047192901260158d6f0446085c10e8c291a2a2db469a4047805635bc0238d350092348c111821718522db468a4049808e34d40158d6f1756012c03c8f331a2a08bc6144047805635bc5d58235043a08a41198c291a4634546a2803904e20832019c02b1ade00946a980331a6a08d410e8229046630a46918d151a8a011c64280e90c2a32847028d76808f00a45d5826f041a))) (q (q (ReplayFast.packedGroup 6 0x40e6472d89f6323a38dc9e706ba276a35ec25d04ca0eaa357c9fd012226ea0e5c32503961b043a48df5104e1d6c3bb86790d5d0c961e6836302be072c3a487471bea1d6c3b687770649138627080c30d791c365a587490e523e82383c3cf07922c022f8cbdd14a1091e2d28246839b07342f846df839a1f32000c1cd00011b661e683cb14311afe1b18afe8d7b38742d346afa0fe0a3a182c2c70609061e7b1829f030d1a9671e81ed0276027c0bc85a88d2b13b459446919bd642aa187c4e7061d19a61b18bf28b1f0b142c7465787c6403a328c15f18dd1936171864a8c8f19947fb4635819a204a319c3e30fad18c61ef87d6881719fc26f840a8c5f0ae4049461b8b72137c306c4871d16033433f8db68bf3172c1f083b90bf230b2304d03d026a38cc82885a9013e07e22fdc3cf075e3f2415c8dee8bdb1af477285ab8c86396c31c457389be15c633f8da08a87037c651453b8b363fa2299c2cb06fa30e228ac3c30fca10b45f5862b0e01143e315842c8a070b3c7d742eb85d62daa272c6d70d9a02d224fc7211cb511ae338870688c304bc6cb441587c2173c2308f80832b0da40ca44138d8245ca207c3c5214e078c32c826681e30f142098b6101e2365a057c09f015e007a1fec2191c6509c681b80a90b5e379409a846a816702cc835813d026a17ba0b7c67f1fad02ce0b7906520d602cc1cf839701a20ff4884821881eb173c2f781d701ea465a0e6c1cd1176140c13884e51086103c23e8857226606c42dc86fb104a22dc8598571026221e2208d1d70bad103e281827109ca210c1e285331126104420787e909ce2052207c71f081e143c2ef87c90f0214541e78e131049103e38f85df025e1efc3cf88b7081e10542cc8518882701147978fdf17fd10461e7871f025e16e420784130a76127c2cd85d70f7e1e44208449f9042127c2ef88a70f92052c3c0886d10e514ee38f812f0b72137c24f88a709c6154c44c4533a07a210a281c1cd0abe22ea25fc3db0c99127e20784150a85052e28185ab0aa61afc86c814b17ae0a9429940f181e22ffa23ec5cf1f020f84719903d08c3020c0ec40f5812e03d222ec3c9080109c642181cd119622ec5bc8ffb078a3ed42d8827101e238ca208c6ab093d09c63568625081e104415890a707da09c41998f471b46376423a82211b8111061f087d684a31b0459f41cd908613940e6847d04a2117481e84410b6a103c20a812f028211842f688a688bb073423e8251088216d4207841309da166c2b98e328883201c26f903d025e050440486ab097d09460e68ff9039a11f41288e33207a414404b813508c2117429d8851219e17bc2fd81f911723cdc43f86fb11161b1c38f84408a7740f4719812f011e103c20a84110a321e743d187a70f2a440c29d87b9109d14ee81e81351c66023c828840f219e17ec29d86c70f7221f229dc40f0f7222ca22ed03d026a04bc828845d081e105420888b510a6146486785fb0f3a231c44087a70b7e1b1c29d446188ba118445a859d1155094623e860908c217041288fbb0362103c431903d086a04bc5cb857088c316642cd88a684a311f4128878f0f3a1182251c4df0bb111862078415082638cc81e808f025e14644538307094509462e081b1082a104c3ba860d081e10445cb8b9d16b23dcc2308b8b17d609445d2460d881e10440508b97173a118421746098b8206c422e840f082a104c45a88ab207a10d42ce812f0a321e745cb877488fb410423e446b838a0e5c2f781d5232e05ac23581f88bdf03442f745fba0da111c2f7c0cf003d17b628c84e71e1517ae81487bc8bd30b1c1e69033219116a61f5814903a911f60e6845d08fa16d45bc86a30ad222dc20a840f0b32145c3cf87bf102a139c2ec4571881e105420985990bf5150e2cc85190f3e3a6a0e6c1cd1049120622383e70b5607546fc81730b1608640468476888f034483144418b6a1054208910308821c9c1c79042839b210c0e68447116e058442b815909020e5c7da448183aa0f1481e813300b61202298c3cf10da14ae3bf84c78f6a12c627385de8903103c208852d1a910cbe7a483e1076e06cc7fd82fd1dce0b5c1d581250291073627285b5088e1054208853d0f520734421832f10ae0f848a78f4906b20ad45bc8ffb05fa0c4481e8e330d461994097808f20ae21d47f98862865f111c272848110850c96192832e8903120482b888a8903104420a85b50a7a1ec43a0903d025e065c1b4851488f316a413f42938ba20a4a0e6c411082a16d429e87b10e821d340d885e9039e0e442a185970b36073441d9133106107360e684791116229c7ff80c3101111e60e684792266131a23cc0c309623ce4097819706b22e3223bc0ed1de511ae2c5808c888f1174223883f08ee11aa21ac3c50b62439c6cb80450a6210d43138bfe88ef0f142d8850f1c6603c420690e688d711ac29a850f08ed06760bc819c88ef117420784111a923074236857088d71174223883f090211ac2ce88ab08ba410423e446b8a1e14d429585bf0df6103c20a86330a861e7423544478902111c28785350a5511ae0c68518888f16642df86fb0a1e14d42f7840f082a17b42f584110c66150c3ce85190a2e04c40c7818d0d4a1f843e8846b0c12111c328846108f211dc632446b88ba15c42f685eb088e1944207841108d6) (ReplayFast.packedGroup 6 0x10ec329854e8dc70f6448246cda26624a2327c8f5121a24dc30d892a8a9f1b5c32745278b6e3ee2119c2cb1d42080c119422b840a08aa28ac5811da913962c1854e81f3177c39b80f884571b8c1a9406f82ee01ba110c0ef1f62157486582211e521754431855f044220b42ae87e50456459427f807d0aaa1454865880909ca01f40a8829719ae332411b8c04844315743f280ef0baa157c1da822b00fe459427f807d0a4e1bc4380826904423432272c6390d6a19b427286f88a4f15742af822b00fa346a115c55f0aba1754077886300fa1f941da837708ea1bd411586f70b06160438084ff22ca149c366882d108e081a366d1650baa13fc03e885500ce01ac4a2452784d2358c610822f1a1908ae36686d70dd221da110c22118a608546cf42218456459a109c5270426088484842139a1e084c68f48778ce21c0243ac30f157121ce0c88bfa90a7214c50e486f8bee21ae2ff865490cb06dc72a486381de218c3b18b7890c73f9c077485b8b76472c6044857915a3a345264855989230f410e8c6882ff080c0bf8ef490a70c3c52c481589da2ada3f1c1310e7217623eec3cd0fb91da609885d905f61da43e447dd8582214a077c7dd01de24943f2871f125624dc2e691d1209a1b4c47a890d102e1f4624380cd0fc503be3f287b901dd1d5635a8b7913e503be07789f301de2de47fd86a30cca36642738b0f161a16dc2ec87bf0f221e7c3aa82ff8aba2c1a077c7dd0e3e205407786b516f22832077c7dd0e3e20545738b2d166a1f442738a0d075a16dc5bc8ffb0abe1a8c332899906d204c42ec87bf0f821f243b087910e7a1e0417f8bd103360e2c07783f4902b175427d84e723a2413440a485397de3022415c82b1ae121462ea8be0909f2ab46048a3c90971cd43e183fe9093030c0628a1686371ad418d8eaf1d21211e02e854e90471574411418183023a42421c5d509f6205c6b44841879e0f2451a483f89da27fa41ec0cd226120ee1608b728fbb15743ee48358b3227ba418c599140920ae2258d60902b037c40a48298b7245b2412c54504f11f763f287dc904717548b28fce903f207c410c821089646da410cd5908b2307a40fcd491a9a114c60e450b836e142a235c3c30d6211aa3eec5d522ca1f7240ed1b9007610aa40cc31f11cd205e26f892a850b08f4142481588de326a409c65f01161232407ced902b2400c0cb480d879e1ef43e48a6d0f02134a405c3cf1c2520266ee89e918b6375a403c3cf07b24532402c36306d22b22400c2c916991ffe1ad88ac8be30eb47e8409d813a17c23e8c5990fa11fa62cd8b2c8fc316642cd8b248bd716ec2f585dc8fbf21b451347dda24e35a23edc3690801013e03b8e1b009e075a0bac5cf07d637e40ec817502911f662cc859b14891f462cd8b2686f70dec35386b50c723ebc13490a08f9b137c496440b87ae033420547c787b2102a208c41117511cae2dd872b18111bce50382bf84e60afc355cfaf173e0e041dc84188c330eac018c3091f0e2ffc2fb80308b2711d420c42bf836640f413990b3226644a409385b1204a1e5c15f8f1d095a16542d983b918be1aac81e812f0c310afe13983b918be16c43cb90252166164c81e91330f0a2de44998fb104da01fc379909b057e081c61747c59106286a3c2c00f0006054a03ac03700e91a562d886948c3329444c98ae10c322bfa39cce6f08fd1aae139883704e60cbe82885b11e7244cc859832f2252048c79b427384e624cc3558b130e7229447de87e515c22a440ca856d13251ce635589330fca1ce450386ab04e637ac460878507de391434582d91a651aae58982731266281c59490570c023fec5978a510cca16741e68bdd0e8a1e443558bd08f7704c441947b987863ed23c7c2031c551e161f588c08e9f432c09047338242455a397c5990b362c8a348c0b90d5e321a139c273166d17c6056801e84e71ccc2d48273140d16a63c28b1284e724cc3998b3916260f3c1398739152243243bf87b5061a2ca43a787771bea1a4430485f084e71d3c34889330b520b6c09f8b130e5e1e3a09fc5b1027e1ad41bf914104e6365a3a7c9330e9e1cce3998a068f5f02f459f90fb0f5d1ece86580bd0f5e2cfa399c93309ce16c449987330d2b1ea434a4733a19e29443998abd0d56434234ac3ed078a06cc859869516f23fec35686b10e4205ec73d8ecb06120bb61768f1d1b2d1a561e28b7921f6078c35686948f53432c1378b6f0d2b05ec36891568d232cdc49984e712661a4458986950f0a1ce45488bcb16711a5658989330d221ecc34a85ad2102264c5488a51032a2b8234ac7a90d291ece3d486951db20fbc2e8908717ca02f459f90fb17e21ebe365817a8d2b24cc34880b90d5e1a5488047a98d2240f471990510f520f1449987392076078c2738d2d0da23e0c16c47a99e3a0f148598fb502a51a6e098819682571a6c095850c8d2324cc39786908f370dcc7ab46918d22281a3c7ca511652205c570474180ce0dac0cc46718ce219b405a4691966e24cc27387410d211d3e3a78b128f1b0ba4894474f8e9e1e1638f8b388e9f2af41878b388e832e7c50347398e722a42397c2c916250afe15f8abc8b530fac11e83c10e5e00cc2d4814903f2428c6fc403382d204d40194739858e2c4a399cabd05822c4a397c3c11d31073616591a48003)) (q (ReplayFast.packedGroup 6 0x16ec29d84bb1f7622943708535039e155458c87bf0f7a1fc46fa83230b76166c86d85a720462d9c0ae815b111e2c3c0648a7c8977229445a84ba916f28f438f8a58916b013482688b390c627ca454c59b094512ee452804d115226ac2dd89f30a760f342dd87bd0f9237d43c08de710da056425d889d0db63d5c1ac837310c20ebc4d848a9915226aa457c8a51479086e1b9821a9153229402688a91157413402648a98b7614ec2dd87bd1bea3a3445483cd03a202fc04c88ac915316ec3de8df51d1a2bbc3de8e4f13e912ee1e6886d13b904ee1db84bb02760862453c5bb23992296324804c9147176c2dd889c913f444c56e489d8f7a37d474688ac8f2b1ef46fa8e8d13d50f461e8820120411b4e2ae8421148515de3b285738f2a2ea2026c04d088615cc0268ac112e244cc55c85b90772273423e90b3143a2a6c62f91cd1545138615a84e08ae715cc2cc859b009a44cc59245738da615cc2bb8b2c8ae701342218577009a15cc506847d14b115ce26f8572913316ec8e4489589ce216a2bbc5770b7201344c783b918be2be444a8a49112f11f44ff4895a2662c948e68adb216627fa3a1c74318f9186e30d870989da23a230dca0513ba1f8c474460d949a1f8c51345778aba15dc02685b90e12175434584f709be17643de8df50c1a0f842e781d91aca152c38580248c1b137c2dc861b0c1a255230dc4df0baa13dc89983b90b721c2430d843518be35946a5885708423e3230dc61b1355224e33f8d649113237427688889123238447188e707620b841af876983d61da2444c8dd13721f8c4d846c9876a0b446c845778aee1b24026871188862cb22bbc6c9156e16e402683d90cfe1c443fc8729111615dc401888d1f0202fc44484d6911b44cc3ec488b8cfe46ba444c8710aa61f82443d133187d22060778a9490d33adc0df48678122266a420c67f14b1149e3de87890a4d20a674680848de7166c0e486f312e11f9e1cf8f0e8e87394c47446df89ee35a2364c4df0da6013436486df07721f9c62f859b0b7217743de87f11bea1d0a3f3c59b0b6e17743de8df50fcd1b2602686d3077211f436480ef105120f682588ea905302e42cd85d509f6323c41485b90bba22544e64829926e024454a46c987c21b223f3c7e71581205e4e6867f14191b7e36f87bd0fd316dc29d47e79d1629623a1c6f31d163f2452c46f3943a457455146df8fe237d44b88e8b1f92255a369c44300991b263648d688d9f13b446b46c98812042c7c0464f89ce193a197c837065d134e1e784d28ca7194c2a7c0e50a9d149e26f85268d33139c829469389ce205a189c3132125006e1ea801a8cf70f34420466781de1bca175c6cf05d5195e1d9865684630f94118463787de1a622e6c3cd10cd006e0b1801a84370eec10d44e58b82475221bc3cb079e0f3450f442587960f3c487404d809a1574438442389ce235215ec71f1659073e26f8b0c809b013415e871f039e2b040e787430dc20ac41cb83c71f6a2ad44b8843714390af655681cf809a1d0c0e7871f084629644cc8b2d0b3616ec1e58a0d0b62176484087c915ce1e041b483ad057a0fd2211c42309ca10922b9c5bb239d139615883971f6a1b841e587e1086f31bc0af88ac884b1b4c2e687d1131d108e4aa82b1072e3ed43ec82b1072e3ed43708a33149a417c3b089ab16f242cc35187bb144d073e5868423039e186c58c41cf88460f5c3a181cf0dc20ac41cb8fb51b3210943288aea884b1b4c2e687d088471d0c51e41cf92a626140e7861b1311073e2e689530da61f42064c6370df61e440d88487019219ec3b986930d9200043f38fd90cce1b7a026c425084610dc2728573009a166c55b414b86d20eb47eb404d92e20f342dd85dd0f921e044368a9b079a16ec2ee87bd1bea073c0ad9131009a1efc2d8814b228219945608da110522adc31b86fb0f2206c424380c91fb219ec4348ab90ee61a4c0004573884627322b8c59b138d13962118743143910965568423886e1d0c21187e91006166c5244423910210dc3a1883d0ae22962000c4250846000225cc59b0ae510de21b88890dc20ac41cb8fb5131e2be4592815f0b3212e221bc88711120f342dd859b0bba1ef43e48df50f0210dc5a8886d11161b8454b90b3138510de445888711120f342dd859b0bba1ef46fa81cf02b21f243c087890b9a1b4c37090a712d219e42f8848712ce1344840843709c9222e444859b107a221a444c74314921d0c50e88870e8616dc2cd85dd0f921e0443b8954910f1d0c4408aa7142e16ec4b5859b0bba1ef46fa8e8d0dc22a7a440c743161a16dc2cd85dd0f7a37d47458a3c90ff166c2cc898c90fb0ebc84248798572258a43bc2bd1785218e38f8a0c8e87011c3a148558796218a3a1d1d10e86215455b8a010cfe36842aa8c3e90c70ae48644855a3a21d0c4e6859b0ae62832423c9c30be22702416c091057636223a1c04713e51cde1d787428dc7420478e8152865316dc29387290f86175a023ce33078a16c407a90811f6a03bc0234147877a051c0df40f58b9e3fec2d88e3320a2220c19480f48ca72ab415d8a7c8c9f137c490454f96ba0b1c5314221808e38ca077c0ef1f62088218fc3d50dc50bde33f89048443157c2aa80ef088608841da85d50fca13ec40b864f125e0f8423e8a85063e101c17b8cba8877) (ReplayFast.packedGroup 6 0x4ec2ea81770d2213b45f046e382624582348c59b008e0afc0bf832f11e914fe363853e82ef04ec26f817711d202e42ea89bd01221cb20bbc7090e8616e42cd85d70f7a1fc444d81770d2222b20bbc7430b72166c2eb87bd0fe2226c45686e311d2166c2dc83b5139a4544360913306ee28143f189dd05c605da3bad13315b91d0e02385768dc7166c023857702fe26aa348c3771c5d15de49986670d2104ee2bb813b008e2ce42da859b09be47cc2eb413b8aee011c2dc813b0dc60214589889b0d8e234c0b187f715a21c9c5be8e11161d1c4651d8c3b15d91b8e09d8577008e0a6c22385b909ee2ab411c817307f90a6e2cd8528827715dc02386e3200a166c04283d50e22401404283b70b36137c5af86791c8a0b3c4268239203e0df414d858117fa017479c813b1d6d1b8e02390050b3602141ea86e30e231b1c5a246e38b364574528469b86e61ad47fa8eaf023605e47b445778aee2832343d0d3030d15de29b857713e519a67f5889a8aef16d42cd85db0f7a1fc444d88ad0b6a13dc45089cc8a6f011c5034529962605fc51e423184621342293ca5122ba2bfa01bc3e71bf207542c0803689ef166c23ec4df082d0c6e26f86c709990c4e44d8fc9138500de223848102e608643f58115006e0702173d0511d6e40f215eca23225628e2118c5370ee905fe1ed860a82ef0c6c294404d87ae182a023c04d008e263a026c047009a0af4026904d02fe149c023817705ce155418983af04622cb2189c0ef150d08c62dc80ef0fc208c474342e7879e0f2457d423188020d8c343417782fe03bc2bb804d02ee38cc78e8555225105fe026904d0d3601342bb88590a4e011c0bf82e715120ebc11842e7809a011c2bb85270d3605fc42c85b905ce0ebc507855508fa444c54142e7808e15dc293804d10b21a6c0bf80851f3229220bfc85902fe05dc2aa8b2d0b72183456d83690fc21002118c17f14962bec2dd866883e70da427b417f879e0f3452541778db60f940d983bd06e608c417182e70f3605fc76f80b502ee06a486181f3003e0c6412183128d373eec2bb468792360b1c53a460d875e0eb453545cf879a19a215ed04d057a149a2bbc04713fd149e02380c9161913de1b18ac488fb1ef46fa8e8d15f10326023898f008e225c06442a380ce0d940cc40c9809a0f7c02380c9054616e449591330d4e2c943f08adb0d261f8a151c443008e2cb2064c0470e22011c02683df059e16e48c98a4915b644cc89a8b25239a2be2023c0470192173c026884d0d2503ee4cc871f130d011e2ea80c901f611f415180ef009a13ec8268857008e02e463e80910f1911f602680c90b9e213407785d509f611f405c874285db093417d417586be1a6a07dc0c901f601340ba9051129903ee07d804d019239b433c8f17017e16dc293853a81f7137c2bb82a30192166c17680fb11020ebc49b82c722f22c1207dc59b054202fc4408937058e024442580fa85db15dc151859b0b7217743e4878105da13dc1d7830509a60d8c48e44f785da15dc2cd85b90bba1f243c082a309ee2004456457785461a4c064857708fa2c6406482a30aee18343438091061a1b4e3df87911ce11a1e23e89248c1b11f40778a7c8aef0a8c07785d5017215dc30680912201183615180ef136a0a8c07789bf009a44cc07780c907d6166c2dc86a7111115de15188e889ef03bc47f42eda0de0322151c0c90b9e213402641e58f920f241b18bce823315dc41940c9823203244aa4119915603244cc81e501de0464064804d0baa1c7c3678963130e0ee41ef86a712f244e40f5913683cb03244cc81190192013438f8649130d04662dd80c90b360bb408c80ef0d9e17743e4878103ca262446c868712c907962dd85dd01de079208cc0c91332032415182ed023207963e4878107b6258c0ae89868233032415187bd009a175411e82cd129a029c0f281190aba13da176c0c905da1b3c06482ed10a1142e285912885db01341ef82cf1c762532151c5bb0b363de42ee41199bea1fc4886908f054604642ae8be2814b0b1405240c9809a413417686d3116e0bb4064859b009a0f7c89986a711ea13b452c85b90c190bb6026904d0da6032407785d505da13b441e885701221b8c442c0b922011b8e1e285b11c66414481e8fb50dc5215e54a871f14f920f61768f9109da16ec2cd889d0bb10bb636980c905da20a649287e98e3e24da3c6c83d0e3e2392176c5bb01921a4c06480ef11fe01341dc83df1f221e340d98ffb16f242cc39086b10d5a39ec7c382ec8f1b44cc2cd86a71121088689986a704411b4e06486930192214225dc3cf03bd07461f28ea88193013482680c9114a074445b85bb1151074606484bb114a1ef46fa88b70b763a340428ffb16f21ab435883c51f6a16c484081b3009a0f947dd87210f1a39ea064c7e903a220a406484bb009a137c3e487810f7e1e443de8df5010a0d8c87586d3075e284a369c5550782029c1668e250cca16dc2cd88570da63f620f2c23d03c920a63f481d10f921e0406484bb0b623eec3708a13075e296440584d3144e0d6435a82e321c1074645780c98b7614ec06485bb09761ef46fa8828819316ec29d80c9079a16ec25d804d0f7a1f246fa87811bce07444368159017e056c36d879b064729c40aec2c32191056e1f281b3078208f405388848193))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3467588e3067e23140d1913909790136025804d13e600dc02380db8ba20fbc84f8ed91e2e06d41dc80db171a022420d404d93e600dc02380e30b3616d42ed87c10e7a1efc3cf804d2266065c0cc89a1133e269c0b181748333166c2da88a2832f44cc1dc8d911d9a0b3c35189c122562722026c59b009a26aa0c3c9db0262280a071c5b7047e14ec07188a11395038e3de8df5043501e676c8f1717fa038c0df404b842201e411680370b36011c025891922ba23cc0da83ef0ba23b6484f8be5030e2fc2025c3bb006e166c023829b162616d42ed87c10e7a2bbc0b18ed917ca2ff417682cd041e0d940cc819700ca04bc025832904ba095a194c5d107de06d484f8a5c80970fbc0da8bed00962cfa176c3ef036a0bb411e80d30d0d0c8e1dd86b50c72432c336919a85db083c2cd8b130b6a176c3e0873d05da2bbc1b2819900ca3fb47df8c3685db058c577429b808e061414d82ed02c633aa176ca2b02c233aa116c657006d01e610880370b36011c03c89f307820c8c2da85db0f821cf417689191226058c8ae817511e6248c1f785d104590bb62cd82ed15de457451e432393e624cc14d82ed814e0f0476c90fd17fa21a214dc59b09be1c4203ccfb100f108fe29d87bd1bea279c74689a880f3084401b8047047e0a6c176859b033e16d42ed87bd1bea0f8c0c288ed009a23c4818816300f10bb61f182d11c7508fe023803704220a6c176859b0b6a176c3de876b047e174448a917311be238c360816306be0cc2176c047006e0a6c1768bb513550bb62cd804d0de50a6e5a3893284373a2c4d44211842211ec01b421184220a6c10d8fbb1249086e1e082cb1b21084601b804704220a6c10d82ed0daa0c8c38e8679006e166c0e78f17017e0ca2191c32304350bb61ac803707d2166c176819f06d623bc026890285db0b44201421b84360dac567429b93e61b244214211806e011c108829b05da24942cd85b50bb61f0439e83c1014e203c191c59b147a013455642ed95560a748678a3a853b16ec14e853a853f0334887429b8baa1b241bb84fb0d26374a10dc6c91265084601b8047210e166c108821b0d9208fe46d804d11bd086e4d1804d1389084649986c913e1080e4028139070a43ac1638a7a83a3090c0e841ef858e2a5204ec5b1077a052201bc09d006e13b409dc1ef0bbd02b621b886c806f080c09d809d0b36011c01b80ad04222ce42da85db0f7a1f043e48df50e7a1e04485821b047e0a6c480887d123d0a6e1f580d303aa37e40ac8581177604bc1b68196847f285443e8a34843716d42ed87c90f02452c11f8363043508fe53d88551549086e2da85db0f821cf420083af14f6058c85f421187e2166c4028139042209cc48f85b508b908461088139100a166c10d85b50802176c33d87c10e7a08e40ac90be84371c1c58083f90eee1dfc6fa87b516a2294c42685b30a75084609c88050b36452c59c85b5080104e61d783ad14e502b67dd8936806f080c09d809d008e02b401b813905c606cc1f283bd1dbe16c41b9832282b7034c4268447047216042c58173011a084209cc0ad0b362ce42da85db0f7a1f246fa8781121604e40ad890110aa243a0adc4470b6238cc04b8210806f011c04e813b040602b42cd8b390b6a176c3de87bf0f9237d43b087910f02242c49b815b14b2034c01b82b51785056e0ad859b14ca2a741d7836910da38cc81e848709be0e141c5808f025e0bb4250415b879621544368a728273285442a8a1e815b166c59c85b50bb61ef43e48df50f02242c0ad8937036602b414f821a815b029c1e0909d037e111c09c80ac843721dc50f415b9672166c2da85db0f7a37d4485821b126e056c0698a5884372ce42cd85b50bb61f243c08fbb122e10944364203827628320aec2e307ce06d4891823f0776404434d413b813a080c04e859b053646ac363821b02ba04ec0424323835243820a4c6b50292450209dc13b05c6027410d832302bb166c5aa87c90f020f3c0ae89bc8537086c04e804708c20a6c54883af0d7e134a230c047140e04ec17183238b621ad41b990e084370274023821b0646166c8d586c71159086e09d809d0b362d543e48781043606cc14f8fbb10ee243210dc59b16aa1f243c0887706da0e1415a821b13990c8e4998fbb140d0a6e2cd877f0f6a2d5209dc09d0276080e18681ef8f921e040bbc36d0e1d04ee04e813b122a05dc2cd8b550f921e041e7832282ef3eec4ee413b8b72202c07fc77f0f6a14ea04ec1771632011c09d817704e6166c04e80ff077e249418687bd0fe2226c35a85bd17fe14a4577814997920dcc32e8e011e4d03fe04e813b02ee27cc53e804704e6249418680910f7e1e7c3c8859b15a20f145e8866517fe39fc351912b161d02762cd8047027605dc13985bd124a0c343de87f11136027457783c103660dcc17181ef1fea14a41f390110236397c7b4805d02e602b67568bc8813b011c09d817704e6249418687bd0fe2226c577813b02ee011c58a85bd124a0c343e0873d0f861cd4276829b09ee2ab456883e7036608f489182e900ce11fc230823d07ce023c056809d01fe052410182b505511cb675b910502a516f60bb89f285471ad42de4177827605dc151470989da166c5dc86918fc62a3a151c047141a0afc49b90050b3616d42ed87c10e7a2c140b182a282ef) (ReplayFast.packedGroup 6 0x58c50289bd1c220ebc3d8878105860fd213fc1631c2106fe2da8b3f0d82166c84389dd115a058c0df87b684eb03f40238a0709be166c27289aa84c31c7c1f885a910c616c41e28b7921023ed43518ae7166a04c426f916084830da41d683f4841337dc0bac3af0796425a07ec013008e05d407e8209219e0f147fd8b790b523ed433286a3207a38cc097808f0467166c587821b8a02083e107851a84231ecc1f780bd167e3b642d58b6502524042104c9f301fb05d40da83e1077203f47a4914f05fa3fec5bc903d1c6641443128eb10cee075432e83ab066e0c220eec0bd167e190c2e883b907c206d484383230e9e1ecc72d82412022458c88c90d6824b2ed406d40fd808e05d407e913307720f842cd8a85080e317c1ac8a070b6a277450288ad137a137c1d882e10ed103f60238175176a199c2da83e1036a166c89982090a6605741be90810d6a18e48c9858104c209a415a9123063a04940a7800317fa081c0ee80bf042213b42ec87c30e6a019c07e4211921a24741b2820119d908262da859b0c3505d60ba821b041228f40ba821b04123fec5bc8625078a06cc02382110cee197432c8b13039e05842dd859b0bb231bc3de889d078e0f5c6fa8e6507562ab419083471c4508460ba821b0412011c58981610f7242cc1088b0f15a2229c577420987c608c47e0822083cf08c415f85b104fe16cc2ec87bd1bea0c8405f816107c63fec5bc8625078a19b40f3829b041209d485987b916de44d41bb83331e8a0d4c6cb88c50e59079e0d98233050a3a0477281e684630f8c188807284231b5476582110049086e0ba89f31356086c26f85bb0b36176444e822d877240247668ecb0b021ac47709024843726ac10d859b09be058463783d71f62273210dcb470ccd084633c823082eb0ca419883c11632011c009817516f21a8c2d8859b042213b43e68a591e7219240978ac107ae1e8419c4211808e004c0ba8ffb16f2189433b86a3228a166c2ec87bd0f7e1f0c6fa879f0e6a42cc89984030b362d2419083c707ae02fc1f4873b059e086c108912b04590f060238013065205d45bc86a3078a16c42cd83c1116e1a3c7da841a8783004c023817516f21a8c1e291450b360fe4859913307821bec0d8868f0e8a1e7c21285011fc61dca212c7470eda2b7400d8c5f11590fe65bc86a3078a0bb485991330783289c526912b0f3a1dac62f801b146505d61e285b1228a16a415f8a51216644cc79c864918be04bc55e8aff02ea0f640af8365218d0cc619485b1008e45142cd8331078213b41fc8b870f99106e8408745161e2b443cf912a87f32de435185b1170e23d485987b907b6245449781310f410f065bc86a30b620f041fc87b921022c443718ad287f30f045bc86a30bb21ef43df8df50f3e0fe485987b9080728a48958a4e87f33fec5bc86250d462d2419083c707ae02fc85987b90d5a0fa4165823d0fa90fa655d912b15390f065bc86a305da42cc3dc833f944e1b8c5264331970e0afa194c047228a281c194833114190ce68998b34866326ac0d881610d1e1d143a38727066244cc4f943318f3e1bec2cd8a050a022ecc3b986c7092222b4097813105462772194c59b065217644fa89ad0772317c3ca43298b3626ac176c16107b631ba15ec4ed10b50a6e2da85d918de1ef41eb8df521fe23b2118c1b10b6a166c24384df0bb231bc3de83910f1208c212bc4df239d05e60b186c71c2104ce2238481019e04cc23b80ed0732028410c81790a0d08fe71f8e10845b2ee448b421b95be1c24498421194e61a44480420f8ae61e8a0f2c6c7234d06fe3b787b5094505d68a28a5316622c048e68ae281ff1f9c31c40378e961fec35b401381fe00dc0ba90cf008e00dc0098175037e166c0f28c330f7a1efc6fa879f121616c41e290b31f6a1c145bc87210d46099c32c8ecb0fbe0f24510912b146107962cd81e516f21ab4358817b1d96149a0f2c6d910da42cc5378855153106fe0ba8fbb034717540ccc4fb0d2635a20cbc2c31425029e0818e3280f30f04053807882eb00dc0ba80130b36011c0cb83af0332421c0d185b50bb61f243c090851159068e4f385b703ca14ea0ccc0470026166c50385b50bb61ef46fa890b1355065e2cd89bb0b6a137c29d84e50f7a1f244cd876b0f02421c59f89b30d820d8c1e481631c5a421207fc5b701fd05d602380370026281c0cb859b0b6a176c3de8df512161f243c089ab02ea421c3d982ef108d065e2cd85b50bb61ef43e48781079621b40bacdf5121626ac1f7832313b9038e1e5886c8027004c07284ed10a10136351851d1751012e02382bf0aed004e01b80470026012c02680e3219e166c2da85db0f7a1e9c1df908713c2058c7da8b3f116227ba071d0cf13e1013600990b30096004c01b859b008e2c4c2da85db0f7a37d44d18bc508f62782025c22d002700dc02690cf0b3600dc025804d0026038c2da85db0f7e1e7c1e28fb516f23fec35186b10cee196415e860b078e1b9c38b40e3808e012c0268b13002700dc2d88ffb2302189433b86590dce004a039c3b707c606cc7fd903d1c6619245c682a71cb6098c00983ab06724052026c04b006e166c023804d126602e447285b50bb61ef43df879f01c6174423c81511032239c5c18c7117021404039851881c700dc2cd804712660ee446d816122ba)) (q (ReplayFast.packedGroup 6 0x2afc33f83d0881f050c58b8231141503fe1be83b90d4e1ad407f4403967e02f43658b650ad242320a1c1431656410450542558cca09521eac3ed21f6099c0f1839907aa05ec12280b487ab1ab473a42678bfa1a0c399414394162a4c1d783f1091e050c0c585b1078a099c52a903d1c664144097808f07aa2c0c5bc90811f6a1a8c5728eb7106608e412c8abe87ab099c52a8e3320a240f41e283f1091e050c0c5809d07ce04cc190815304c721941318ffa84cf0f142d883f1091e050c1e684031676099c5818c6d0e8a2de48408fb50ec21a8c57287bb1665099e1f8848f02860f341e285b103662a4c1d78ffb16f242047da87210d462b94599826702620f5455f83e51dbe0fe616f82c307f10f561f8848f02860f342018b3b15260f540494403878a123c8598fb51ff62de45728b330e42103c351859d02621e8459b43f986d2385c12043e982ae1c6219ec3c506790f5615c8a9287830dc41f3864c860f20cc12cc23b05721d943ab830704b10d1e33f8d8e8413082474541c1859a08f45a94171827a07020a1cb17028608841a3817084a7059c3638b4e82e3094c0b88a0a87570f3c3e5417195260b0c719903d209e023c0978ae502e22c0c1838ff684a7282c5498abf04760b5416183af079e1bec719904f011e3b1c572913d06ce2ec41298d870ea20de459e877082e340f409a83fd06f205c43738b788287050c58b43619a8234c20a1c143068f3eec505433987da0ce2108c3c3036a08420a1c22116760d1c1f682eb0286282a1a3ca0b15262afc15c85b1219e38cc81e8e0b068e0a9c7fd8b7914aa023c0978ae51606103c33286a3019a0d6c59b8ff30e8a32920a1c1b30b6240f470583c5054e2de413381351efe3b7a09bc1370286007a1a3c2a71ff60cfe72d8eca86731ea42c090450e321a043a742eba0121b5476583790b121604341868105d602d4358861d0dfd03162c1866d0ce21bf43a786a081870314061894e866f168c2f34247848e01fa0f3c18903cd0cc643c898686530efc11a430986ce24fa159c36106ce25ca01bc037178909fe10c81c484c31eac3ae4225817a2cfc0da85ec8443265c110894d16f608947ca826d215201fa123c5a308e908968c58fc51332091c4a6897112c608944aa8093056a1d8a123cb7b2316189433b865d0cb21c841dc85a3129a091c7ca42518ab217e2123c1b307be3ecc204840721be393478682b2844308844c38247129a06244c18fbd12f2258c1e286011ff6155c4aa8721081e25c44c982b900c1091e4c38999129a1bec4b1898f0c022de47fd89550d62171c33b865d048e18bc4b842478c0225540d8905713220f147de903d0ab244a44c988650a020f942bf80850e9a2f12116c35b12810886110898f12e225347e6860111ae2554116870d133108b630089551f9a235c1e185a30e0a19b4235898f0b92048476087d084430f0c2ab8221130e266446b83cf05923ef44bc8367075a0fd43bb8df5129a091c80e895484433f344a641f3919e024449d41e7817a47442d285d10c05052634985d88097052485981e702920efc0258103002607cc2da90811f6a2cfc2cb86c1045907ce009804713f901e61f785d100f23b6484f8f1717ca2ff47758089017905ce0a486570205052602581030026011c0a481f3057e433c0c2817283e7052402581030026011c0f3822104e609440f942218206079c2e880130292012c023888708f245cc0a886c1044216d4116cc330f7a1e9c4f1827f13f508864998667030e1abc05c8c708293012c0818013008e05248678125167e1b044fe81f393ae278c4f681630be21dec3db41498096040c0098047030a079c1e285b100e63ed4110814908ea33d40f98a3715d636648ae422195ee2b641af8af7148e2b64585815f0b760eb42e641e78096011c0c2801313fa05ce675814982c6058451741479db2111c78b81730432051c2f7404b8622040c867804b21660c42025c013149205242cc80470026040c188804b03ce0f1476686b316120e9456b4149808e004c188804b0292079e1e28b0b148e2b641e685bb10da1dfc3da91131f6a2c8a025c311020601cc34981e7111a012c2ef87bd1bea040c5a483d722661a5455a41e782060c44039804b0d26177c3df879f0b62460435183c50026079c512912b1f6a29120f3c31102061a4c02381e70459052661987bd1bea29244858b0c8207004c5968013020608840a48013008e2ca457c81bf8b720f5436381bf0aea2d120a4c0130206088418885b1078a0984184832902ba0522194c10300260884188826106120ca41e785b915b6202c1d683690efe10043da87e10bbe04cc349432980262c32190c13305ce08e2184c013161a0c2435c8a490fc205fa184c01314920e9456d42218e3e2c32081c30907c20c4481e8e3320a244cc17e90b30fae088475b810303a90c4600989fe8613004c0238f91165244cc5248af9164a0a6e1ed81e4850b1fec3da86930bad09d60098a4884c3004c0238b28837f226c0b1853e81fb090c00f4013808e004c07e8261037e433c0df8047002603f4130859b04ea0f145bc90b31f6a1a8c26f84e5067d09d652883c51ff62de48598fb50c4a1ab45708b2f114e2bfc765867902f6226455e41bf808e004c07e826104ea0fbc59f86c10a6e16d40df90871d260c8c45683630792) (ReplayFast.packedGroup 6 0xe564f987bd0f921fc43c082a3075e28341e783f70e36226c45642a388ba26ea14fc7bd0fe2226c04241f98df23bec38a41c782ce057207ec1c705de141c07e8017209e26aa0e3c1c70b2e42020a0c14113e9071e17780fd053e01e207ec5070ad2141c82780fc815f02bc0e341a3879a0ebc2dd85db1d8a10040d183950f79068e1d785bb0bb6203445640fd81fa07e450985bb03f2141c4dc91130f7a1fc42c181a3137e26cc44d855f137507e607e81f9093e03f428381a30b06100c8a285db0f7a1fc45288a59113628ca0fcc58303f2281428381a3075e16ec50685751159068e1bf83bf03460a8a0fcca050b06141c2cc89f3141a37c41ed81f911d1160e28385d507aa15bc2bfc8710dbd15de12f8a948ae320c42ed42af90ce269450741f989ce17aa0d1c2e31d7a068c09b41d180ae41720d1c1b903a103f60d18571109901c611c816b02d221342c5879301a60fac03881f9055e03f20d1d083034515d640691128947178434243d387a6128a2b9c10301f515c62c090808acb166c4a3453f8aca1a6229dc04b008e264a29bc48d224114ce2ea84fd0d3235a2294c6f1063912f60c7887281fb03f477144238d9e108a07fc37d097a03fa293c5f70be61b92061c0c311a114766fa8bc51305141e85990830622253227bc167010913c67ff82be89cb16ec74584e3239512f6168807e856f0adc75244b989da1caa251c5990ca11286277885a893f16644d34415880642cc50342ff89c60bfa201d08309210c8e26f89fe8523139c47a41ff82ce31ba0cfc0791535048627785d8818b1ad484083230c72432c2c0839f0cda031409086f90c761c5203cc9cd209e2a6c2308970802f01e400b819f106e2ab20cfc0171536005c0cf9083093d067e32b801700f22ab200bc079002e100c0cf409d8ba206d404e419f882a005c14881ff033d12064bc801315b5067e0cf847b862225e20ffc29103fe3ffc00b89dc882b1054148801707c225e408183b90b5a11d4203441580f2005c201c83715a10f062768ada8523005c03c8ad0851b3adc3c28eb483ff01e400b8ad1065e27720ced0cd22dd051e0ce90991e6d005e0a380168283226c5774017802e01e441b904f13e5005e03c8141150a005a0e2cebf1379005e4c38103002e27ca0a0ca8500f20a345428b19061e2492064c0c9027f16bc79c84150389025e0ff829080f301e404b8a9a813b16b4201409780f2027404b8ed902b23c5c05f91bd079602f459f8ae10cf2190c36082111cb629c484a82b91d7e050456e409780f2025c240409d813a01e486789dc813b01e404b810312f1025e03c813f2082277203cc09d027e11ec2488079012e15c41e081471396271c4e189cf0b6a1c7c33440798922127c03c83111279127e08189708923157c023447b827e027400b89cc844b16dc7f48b28813b02740a3c225077e1ad438080bd214a127a03cc14700f111e615c89bc813b04fc04e8fbb10c6027423c8fbb141911e604e847907823eec858855f0ad2034223ccfbb21620286025894c813b02748278863209e028450640cf875e0ae485b40a1877e033c82789bd0abe15a41e583af057208ec7e4867f0fee1fe44568a07140a1c9c3ad86c701420eaa04ec3f1013a0a3623d80fa813b0274146832780962662146d0411419027635a828d0096011c4a6809d17fe38cc332808f12c641244c988ad1a321d42146d0410bf626f2068c9ff115a281c18d8a0481432ecc193828c812f382c80d80a1012e0342130d1170e4907a616c88f71a6d0576363889b1f462eca0a0c261176504fe0f4814102ba245409f88e882bb050433381e908f22a6c09f90b102ba089440a857122962a8c56086c70e3e2d0a23cc47913ba433c6f5848195ce12e456d44798796199c09f90b102ba089450689ff107e22b438f859b08f105060a081e9122a413c47444798d8e2d0a0a0c1e902822a6c82789cc828307a424081410e3e27748678ae682830fc423c827314e2277442a903d0efe05043da91ef15b911e68e8847889030b041f8904f210216b405c82d9137a27fc235c09118ed11764df889b136507a60f489790d6a2de44a641e987e206d422e83e708d62454486908706e60b8c1df86b502ba040c3f4802911ee23fc33283af10aa1df40f4446b88ba11ac38f908715ce11ee841810288d71174025908708d62a6c23cc30f15cd11ae2d6837305c61ad485890e088bb11ac48a83bf0d6a11743f48b79214a0c42235c461158e2a6c235871f17d22b9a235c2c106c60e143bb87590ed60c3c31b8ae688c31ad48408b790b5a0c4222ed08300950ffe2cc83fe884b139c815441b82d63cda207c3cd1bc102260da83ef017a2cfc78b80891db10cae1eb8e4a84030b841008bc502ce0caa1f4c3991e790f460858f1681130224876423f800a000c278420d800a23ea091c1231d4d050e0bc8fa30d6d01662c3858d07d20162096c143141503460fc85830b0207640eb839f01a217bc106812c82873eec0a141798b7e05e2067c2e320da05b42238371019e04dc86a81ae803716fc00d86c702c608fa1a3c3d92071050e1a3814301fe2c5a1a3c40f1676050c58b83b915ca0f441c08f8b0c9244f489c8b03157e1a2c1ae834687a3050c58b913316662a4c57283b1081e2cec4cb8131227a3e6c7c88b0305c20bec3af87590c92))) (q (q (ReplayFast.packedGroup 6 0xb6406f884919510a16142828304aa15a4587831516310a16008825514790a0e12a81cf124909562b4801104aa0a0c148829901fa0a7c6fa8777050a0eb4538429f802209541418291203a0a661ff8a1085230a0c12a80110f7a37d480e8a12850b0f3416483fa850709540e788fe84ab095414285e905050a1612a83cd039e0f5447b90c90efe1ed42b786990bbd0a0e2b481cf125e073c12a8599050623dc0d18936850716641e683af219245dc3bb80cf126d09fe3cf8271a17a146a12cc3cf0801095612a80110ad2293212ac011039e0a4407e80b311ea0b1c2d78a270abe0f142cc83af0b6e09cc2ee8e890f7e1f241c687530f020e1412a9161025e0bcc7d542558d460bd412a8bfe84870d7488841e1872e0aaa0e7d041016507161ed83d7155d06ae2cd84b882e30044509416d86ce21820aec7bd1bea04f67458aac816715a4059413986ce471a067cdf50fe21842059c0b313e6033c41883cd0b760eb4068c3670801033e00889aa816f0b841ad8eb2816703f44ee404d817a2f6c32c9094802315a4008401d875a0eaa008c01d219e0044059804d10ea2cd2008c01d0166005c0268011126224247e487fd0f021fd43a9867f07b21bec47e8e33011e20dc491868b11ee0b64067873717b20bc439140b38022007407e8609016d013609c801d002202cc185906b057e41b481e812f01a2013441b84e7100e14042dc85990bae1ef43df87f10f3e226c83985190b1210842b78e368273007400880b3061641ac15f906d01a201342dc8599050a0c7c44d82f720e50346059804d002200748cf82bf0b7216640f08693053e175a059c01d009a0044059855f057d02ce2dc85010166034481e812f01fa0cf47198609002e166441b88f705b2139c2eb87bf0f3e146c3518bff096a343417a81ab1b59034641b89248167182400b85b90b320fc41e783ad11ee3a1a026c0d1009a004400e80b3057e0c2c83540b3809a004400e813d0b6a166400b903d1c660c2c097808f20da452c0598138827b03f405bc3eb036a40f48288e3303c20f1405b82430c310136008804d003904e6480890f02d6247a026c04d01a320dc58c40b381fa04e48568e86809b03f409c83f10b6e166430488f71b622b02019c3e1076e00cc82883fd0bde106a008c04d0b06013400e8011016620dc58940118b32013400e81690b6e09c400880d1106e2bc423e8aea81a316642db8271106e2c6444d87fb0f6a073c2eb4011809a00740b48071002220dc54f4011809a0074038827101a20edc1f08033158205740ac80111e6e04f42f740d1955e0c6c553404d803a05a4038801704e202cc1d6914b009a03445478a6115162a0c53b8fc90d8e1f1c170835b07561fdc141832c81a301c40b68ab8809b007405980d1152216640b4807104e205c413885b702d207140388017207a38cc097808f0099071653d847d14e9013654384df0bae1efc3b08791009a20ca0b8ca6514be0c6c52d40d1803a03440b6807101662af2068c0d102db01c400b8169207a38cc097808f010a05ae11d82b9075a0d6c12c873710661de4351875320fa2ffa068c16900e209c4068416980e2380c22383e706f21604325839905d209fa068c08515820c6c55b4071909a08e406985810b1605ac0b48219011a05c400f401d940a157c00e883713e5007603883f104e647bc3e4878101a200740b68017075a17c441d9087138505b603883f104e647bc3e487810f7e14040688599003a05b42f881c51e9a26ca0e2c5f100e20fc413985b5003a077c1c783910ee63d3424387af13c505b603883f104e647bc3e4878101a2007407e89b103be0f247a689d081a300741f785d100e224cc8f787bd0f4e034447281d902b2104a068c071126647bc3e4878102da01c449991ef0f921e0400e80fd11c217c417588e2803b281400e80d100e2071441b858713e907162cc88eb1116237a0b6c8dd10aa237a00ec0d1038a005c1d683f10b3201c42db816d135e00720e2c3cb079e273a0b6c8eb11ba17ec46f40d180e2467c068883704e503462cc85b700e20fac2ed87c90f021ef43f881c51c0641b40b6858101a220dc4da88e513ea139c26686c106f211e41a989ed01720a64162846a81a326f407e807101a216dc2ed82a38f921e0442240d181a226c20e2c59901fa11740e28baf0281071606885f111c612ec4f540d191c2277c2ba830480e3281403891bd140e16640388ed9237a05a48ec809d09ad026e44d8ded0be101c6502883700e2026c1fb89f1139628242fd89ba813701c48f787bd0f921fc43c081c50a6a0a8c18989f510aa273a038c837047205a40b5919f0f26034c038859901a216dc07e809b022e045426d82b5072a17722c3c9b5174627122c1c837161d135e2db8ed902b23c5c05f8f4d0b06135c41b89ec8b073b640ac8f17017e160c26bc4df090e175c3de87890f4e135c8348bb28b07005c1f889b70b06161c3bf43ab86b60eaa2c4c41715410efe3f883be8b0f1ed419185d68b070ec44e389ed13c60ae41ad8e9c81a30344506457589ce23821fbd06f07ed11e61bc83a198c60d4c1a88e05040a0e6412280b50d620e82209c4131765071683680bf13e628341e783bf0ff21d6c4e684790cfe07121fbc9f3002e452c50683bf0ffa1e041fb849f88f227321fbc3ad0ffe0fda1dfcfc91399) (ReplayFast.packedGroup 6 0xbbc41b816883eb22f40304169939a2774456813513550186030803302d21c7c28389cd141a27744a683cb075a081c1b487e5093e0904207877713561dac8438b3f115a1b048b5406180c2071e0b4871f00662832030c169006601847a68ecb0cf207064e689ab113227fc3f2849f1d4a26f2030c1690066071c2da88ad139a26ac0e089ff0fca420c24f806113b9071e00b8b3f1db208443608159115a127c1a1416d8732451a0b4c03313e504d61ae83d70401046609889ee80e33cb4728805b80b60452019c0710b623fec33281191ffe08c47dd87971e72040c047812f00663e444c185070902258c817897080673fec5bc862502323ffc7dd86770c0a16c479c8797046206cc29a85d51ff200cc09a850d0f89046608c816d2082415c03881190a0e3eec15381c682333eec03890411ff2413c15381c716f23fec356802b207a04d471985350a1a06f4097808f0cca1a8c2ea85d3002e05a40fa871f160a046459641f584662c320e3d03d025e3fec719808f0cca2de435190cf067e07d4042821702ce071c56d8243033d085e50e8a1303a2289a0facd99147a2c340fa84f70485046681e812f1c66023c08c41f584362aa20e8c3ad1c6640f4047812f060d071e41990e91789070e13a89548383166c12b407180e241047fd8b790c4a0f141f681b321663ff419c86ad1cf63fc48ab8ecb202a40f20d1c1c12082413c12a40719ff62de41e285b102de01c48f581b30a6a175407d81c30d5a0a9c81e802b026a068a0b7d041020501c68f5807123b205b68208572816f02dc0508017139a16d400a829313e60da41d683cb0802085c418416b8cea3d5205bc0a1002e02dc50689f311a63e4445640b78b6a0da41d68a0d02de2732050c01520820a644a6401da082005614c80470096264c14c80a1016e08c413383b9002a16ec025801d059e364414185dd0f7a37d45e28940816f028400a8299009602dc0ad91331332260c0e3899082b70a6429d40b79f2202860258299130e0a64283804b014225e2053cbc512e5028614c804b131e0a6402582830b3600541d685bb0bba1f243c0816c80630334897401d85320054025898f053a0bc200ac29904fe005400e82cf0881007600e8299002a141c1f080a70fad007600a81f504c5005614c804b12aa028400e82990a0e011c02580d3109a16042c58015170e08e48ec83eb03660f1481e815b05ce00c405b81d0803b0284867829900960aac050801d02d509fe025895481430a6405040a7814e3cdc89982e683eb0b4414c804701b60a6416782f282670a644aa40b7859a04cc11c8bfd050605640fa8979016e07ac68681111c65098e31982f482d70a6402582ab0532141c8948e33207a3eec047812f04c6012c0b582e9050616dc13f82f70bae19943df8bff0ec21a8c419898284c70f141f3826285ef012c2db827f082105ae4b6898512fe05ac4af41d181da3b7c0e88e310cee39fa17ac29905e70bcc19382990096099c2db8283082d0bce14c82f1809625c200ec29921fa0ba40998047009638cc81e808f025e00744b7896102d6260200ec29921fa0ba4099804b003a2662174c04b130d00764b88331003a260a05bc96512c2257405b895a8557141c00b89508547210450e429980221f9414c429f89c62aca14cc56f0baa15fa144c2cd047a0a22148c67f155903161bf80c482431664090415b82b60c8206dc83701b50a1e2e29154802b003400a40c9876e0322142c42304410a0e7bc8220838b0f340e2427f90fe0882133c2070ac904fe1db813e80b30e7402c4173831605ca112c18b08c101e617780788207062c081404b8316012a009c48f0025081e0c58310832f0f2c14341718b321f8a046c4710c25005600a808c82ab11c425740b38fca0046059913300222a340aa8599002202cc0b88cab032e15dc47f4197802205540b880b319560edc1c08fff203e2a1c54a840b14c505c600889bc82ab00440b840d185ea0bcc8b040118ade0044299407385c222b2008c55f01fa004405980d1032e38cc047903d025e16c41dc815500e60ee45708add15ce317c0e38084832f289c719808f207a04bc2d883b902ab3ebc62f9025056a191c04240d181660ee400880fd0702317c80f8b8d2272351c68b856f032e034417982f5198635f40aa8f010de2081c6158d71044634920cbc1eb144d03464ef89d913b6071c4e840b3832e02cc81e8e33025e3fe404780d1161e15bc1128b0684872ea481a832a839f0ec40f58242832f073c58680d181a2137c059826701a2166c719808f0b761b4c2ee40d181663fe407e8267079a16ec0cb81cf0c1a29ac541859901a1099e0cb817084b316e412c42258b3613a421082250f7e175c2bd85790c2908963c8879f0af9065e2af8569032e073c05980fd044a099c12a8e331ff6023c332887b1579099e0e780b301fa09541338ffb0cca38cc047887b1571099e2d883c50e061a8c2cd850123de09fc3df42558b620f1438186b10d5a06cc17583ed04ce39ec018903c844b073c05980fd067a44fc07e8ada8347143450d41978ad2065c0e780fd03461cbc57082a30449068e0d1859b075e0b0c76241a38fc2068c8f78b2483471f243c08855165a068c55b4197839e00443ec914514b2176c1e783af0f921e040cb83fa839f073c141828504aa00441ea865307aa)) (q (ReplayFast.packedGroup 6 0x4bc047820e80d7006403582ef04920cf4023801305ba163a039c01900662c3c38f8b3480d700cc00c88b2808f006401980131051006601980130382011c00c81030fca0cbc50980192266011c01981030fca2a344538f9114f1006602381c1003200cc009814903ca258c2cc80ef0fca0bf44c9809d050a070c03589710bb238bc3de83770a39011e00981c1008e0cbc06d83b116f21a8c8998073149a07ac033836b0262066c87c830280e7011c0e08b790d4601cc1bb88ad217643a40e7407384920ee4009841880d71664009828510b6070a023c01903ca166406d81c11ff619945bc86a30066004c0358047050a264c04e91610bb204bc3df8d970ea6023c052406b802600640e0832f12aa00cc00c899901b607045bc86a307b601ac1bb8983039e40a43af406b806600644cc83db001207ac0f2859901b60bbc0e08249067a3fec3328b790d4644cc00980731b2e04bc03a80eb057e15744c584ef094201ac637897118620564115835d130503ae2cc850122c2146c3ce87a31bea1d5c2d380eb014901ce1ed82c500e5036e00c81492266036c098859903822de4351801301f60dac3b387a50e7e44ac49991c50aba249a0e0c03303c6070408187e51379079689980191321078e12483b90066004c20c81c10402040a0eec1311409070600c894c8293004c46b401980261aac8728149226620dc5028599003220fc4e6885b1355006641b838102920ee43f2840d21f619ac0e089cd135630243a4875b137a03041ec83b1057608ec00c82df05c222b414583dd023642e20e0c0331419052600986ab0345036e009892e813b16d42dc899480e7023c57e40338026175401983390d2a0f5405c869309f6068c63e804d9ca627fa019c01300e602f433c8b3f0d82421c1f785d1036a036c02682ef17b6027433086930382153c01988ac80e7036c026807301ff004c2ea80df08de03fc3f28693223d03fe237801301be0b642a78c9681b7036c00990cf11d1036e00988f50b76004c026890d00e63a2c6fa87bd01b61ee43f287e10291036e4868e8b1bea1ddc1e583ad11ee23fc1fa8ea506b619e4765891c809b01cc17780db002605a484390cf07de02f459f85d1036a2f6c0268661013a03fc0e0c3c322460d2486b409d817a2f6c32f908723a20fbc2e885ad013a0e1a07fc0ff1389027605e8bdb0cbe2cfc3688e5b009a47442e881b50b5a027437f87ed04c105a64278df50f7a27cc82b8b0f0b32109206dc07300262492039c07300260774039844301b501ce0398443002605a415f8cab038217540f18185115a1a543f2846f01be1a4c27d8c93038501ce0f1816900261a542d884431956061415f83b7038222b423a80df08de01cc4aa8163238501ce0b38c9116e20d7c4b8807312c5078e80281698026078c1da86671f8e0b2c26182ef02d1078e17780130baa0ee47e382d722720f5434984fb1a1a07ac4de41d180260712039cc090e8a0f5c0d880730e45071e0f588fc838b0ee416b8fc683830704009869503450706009890d11ea0f5c2218933034632ac46b8b490e8a1e7c8998b79125e1a8c8e941a3802623a209ec4ed149103fe32788350b6e17643e18735136a20b44f6403386863d841ad8467006503d61d683690fb9025e1d6836705920fd2030c09115f900ce1d690b48027018407a807f01ea01840098097008e00cc16882cf082a0ee42d691390e061bc47c88ec917be084a07ac0610772004c04b8201008d025e2af80138026018401980f51326025c08140fb876207ac1b5830281eb018401983b91f5e0e047c580ff05a244e45488ae103d6341c1ae8afe8027018401984430026025e7ff8a06802701842218033012e004c5944097917a01860308097038203d4201916881eb03d40e088b281eb16dc04b81c1034603ec1b4813d0fca215c1d6871f00c203d41e28b79237e22dc7da81e30d4604bc1e68b350dae431c4538159160a082456083e5040a0fe41ab41c1812e01848e8813d214e19e48269041038104f62488060812f025c019841515a1025e4f981c7034615cc3f2885701f6018407a83c516f222dc7da81e3161e16644538aef012e2c641ed813d02b21bd4115413d85fe31ba04bc68b038a2c64556813d0cfe08ec27280cd0e922c1c3ad80970875071e03086e123a20ac41cb8fb50346011c82089431346278445389ee8347157c030c03300c210545704061806616a403081a31652410450341a38346004e00989928347281c0d185b116f23fec5c38abd054e1a8c19f8a9103a22bfa030cb13006701840e383df059e464c01989dd006601840e382cf1f5e079489991350421071e0e381e580c200cc0f2894d07aa081a0f2c0610066476428189ab13e60f5417583cd13fe0c8c456859b03fd01860fa8507006601844ee412592f22b9c3ba8a27158e0f640f2406180c20ee462f8061226604940fa803304232834456894d0036281209aca27056e29c2092c1251f220182092c12503ea141c01989dc824b01840fa8033024a04d45519133133a2724453893c826b018401981f50a0e44cc0a88125171a04d429a8185134227944a08161026232ba09ac061077207d40198135040e08062d68474826b04d449c412580c207d429a812483eb01847c981f500c200cc1008017175e03fc3ba83c715ce289c1298ac68403) (ReplayFast.packedGroup 6 0x27ca05bc0b70001036e00c80910206410404880c307b2000400b80130cfe41cc3fe87811016249206bc555057d0246018894d0186004c187809081932ddc06440d580660cbc00040918026028404880190d16030c2ea84fb0d26224a048c09111ad031e2aa80191671030e0639133018603940008017018a031c177818b0032040c06583e10b5e0edc71e8f3903da0a32063c0c3018a000400b8013018e14ac07140c38032029c50640b7802602da053c019018a040c82080a6815b006459a403180260a62000c031015a26740188019015a287c2dc801300020a644a7819f0066285c1d683691fae006415140ad815a00c44d540ad80260a642838031144e030c05685b90062004c00080d5006628f206ac67f0295030e0188013026502b6018804d80322962018c04d00622732026c0010062030c06a804d033e16ec00980190066035c06d855301be02b43bf87b500260a7c2ef40df80662ab206dc033033e004c00c8aab075a0da47228fd681af067c00983a5155901360268599157101364e683db157216ec019819f0026444c026815c81ab00c4009829912e1030e06180318026200c01880cb80322832018c013100600c2026c3ad009900c6000803300260a6428380190062031e00c8b1880630314573801307ae16ec1d683690061031600982990032266203cc0191bd6040a026c0130fb5000600c80130002214c47a8001809a01e420a80010a0e004c0d58c091bea1ef48f788cd018e4064062801301fa0eec57c918f1649031e2838019166a159c5904001809a000400980c5a16203f2000c013082a006449b9019123a0b8c2838371102201e41eb80fd077624ac2cd8145125e47bc28087bf22a246bc5de825b0f3e1b0c362867d0196031c0b280010a2e1464351812f08c50136009804d018a035c06d80d50cce0044531897101be067c0ca80ea81bf035c00980c501b60c5455c40d581be2ae40cf8013139a03544b883a501d744cc55640df80260c5206dc0c301af0314009830f018a013400c8ae7112a16645068b3501aa266407a913316310316062890c81ab004c3448010818b004c40180a681130b5c699404d809a02240618ab70026166c12f40c380322b02044c047181237d43de80130356012c594898f23de15a4592404d921a011c499801307ae022406189250d9a031480c891d07ba409c02640c58032004c12d81671f22247a061c92b0026166c0538915075a065a053c019126d0226009804b11ad016600981e90fca016200cc0190026029c1ea804a8033029c04480190186004c02587e5093e0b5469b40c3803202244f940a780260a644a68089803a016400c80130d2a022202cc5d500b102460098deb002102263f281e880eb049c0a9406b91ae0b1c4b1406189c6281c2a989f8803b004c00e40478026208a00cc04700320b3c3194047802601d402386950031011e4a6801900263ec400840198026011c00c82990462141c4ee4019802600640358172803317540238017003201660098198808f0f8c02c83b905de011c009806100eb05cc2d691810dea2e32035c7e50389018600985d500d6006403a8cab0d26018203ac06b0032004c45e8947127224f40d588ce80d7004c14c82311299018627d80df018632b2026c01313fe23a44e681ab1355011e59f8b8d0c663b6478b808902521ba48918ee722c5006600987e500220062019c01300650066009801880673ffc00a40198186150a009c019008e01ac03080190026433c8598a268027006400990830c72420435a85070b0203141bf81f90d9600cc00b80bd1e2e05ec06b80d50c5204dc688403380c226aa009c0610032004c2ea8033144e005c1ea833909ce0132030c04700320184035c06b22d242cc459406b8032011c3aa8ad080c30184273807480c3004c2ea806b00ea018428390b3018a013605c804d2201018603a81c9008e0064009806113ba1a5407f4061808e006403a806b0392004c0b48acb06721a54534809100c101d601990b3034501ae84181c9008e0f5401980ff02d1018600985d504922212023c04700c2420c0358a85038501ae023837b00c201d441b8047210642cc1578013017204f42ea856f09fe31f2030c047210601d428380a7039a0df403583b307be101415a90b3141a26f44ff83db00c1029e02380750032067c8408597210642cc15e89fe80eb004c0238073a16623a2035c657008f01ac0098073065e011a039c019144d01ae00c80130b7600cc03587e50cce01cc08180750782036c2cc885b0bb2067c3de83df059637d48139135014d036e00c888710b63ec40cf407580321dd2039c06b0fca00641f18073204e1202039c033003201ac2738339033e1f94443885a80d7011c03a807300d600cc00c80130eea2b9c24089790012139c04ec3db0b320f4c1768c6f010a0afc0ac8377045501d6039806b0032004c34a83d508f501ce03583df204e011a035c019033e011c03581d1006630246fa87bd0b76072400c80130eea04847c88ad5024a157415f406b80260b5c7d7404780322772019c0190026245200cc0190066004c035885701de16a42da87e50f72011c3f080730a0201d438f8b2d09da176445987bf16f21e7c351827080eb0064019801300d6215c07785a90f7201cc28087e50fc22c344598b791ff61a8c332903d1c66)))) (q (q (q (ReplayFast.packedGroup 6 0x4c00c8009074a27ca019c0010022228400480130532010c00e883100c1006600982990095005e00489aa802300448998043002e00640198046809700244a640478012004c00e83cf01121f243c0880b03be24ea019c0170086004488580090026012c13380611285006600488e8802f15a4008c0090026010c0088031002e0eb400c84d30efe131c474401986d208b200bc0091062002400b80430022006401886670b5a00cc50280430b72004c2ed87c10e7a0024098847f11d100ce2dc80130bb61efc3b080091282250c49d83b90e061a8c0e740198032004c04d88ac803316e42d680090032004c02387bd0f7e1fc4019879f0282226c4a083b913ca166402c40478012004c2b840118086005c02383ad009a0024009801100c216644748531129101861d68009002609641b48308809b00244188001047a0f3c2dc80131d0e0ad47ac40478012011c0a88f9100990166693912a809b002400989430232330a023c033002d010e00480ca8067004c0594017801230fc009801700660eb41b38258806700cc009815a8067002461f8013002e16e42ed87bd0fe2012c44d803313c225041dc800107be004c00882cb081100ce00480130096000400e83b900660a1489a8377059644e405c894703e6322464680d1129100ce009800106ea004200ec00913e5005e009804b0189002600b8059003a002400b801309ce04ea004c0430012005c1128033057e032456840338066018403380430012005c11280190206000400981bf009a37ac02384e71c7a299c047846480cf010c0048017044a006408180010026244c0648047057e06fc488403380c216e403383cf0026007401987c90f02077c00b8009044a29c41f8801700320b6c0814067802e0894021800107d6007400c81030b5e062c009804d076e3ce42738e3d03da023c75b81d5017e019c07c404d802e08940048ad08087010c04f80d68087018400e8013002e16e4112800915ba444c00b822500121ef46fa90f7144d00ce0048017044a004c44f401d8012005c11289148013006400b81032082004c0048033002e202c3bf87b50bbe14fc00e40338012005c1b4801d0032040c009910b00de177c3e48781070a07bc49b401d803a004c00b80330b720024405877f0f6a444c02185de806701e400b80090066013400080ef075a00640818013012e01bc8ac8013210a01aa03cc009075a005c1b48013057e16d405685990262444c20087bf0f821f241c587610e7a1e0417d819b044e0e12035c2250032004c101891e8067004c0048017075a16ec2e780850032005c08180330152004c0048369075a21843bb87f10b7601e47f786c11fae19e41e6806b000244bc05f8f250b9a05643c784768067004c004801706d20eb443087770fe216ec03c8fef0d823f5c33c806b079a44bc05f85cd02b2173c1d283f10032040c0008667057e22b479281c90f1e00cc16e81e108ed01e60358013002e00241d280c680df0064273893680d7005c004836900d6004c1d688610efe1ed43bb80cf0bbd01ae00980170b7600241b483ad10c21dfc3da91130159002603c800880671fc46fa85af0b4e436c8118b67017e056433c86c11e4a1e3c076806f015d002603583b7006600041ef80610032005c08185af044a062c009800901923ce40f682bf02a63adc4698f3710ca0a546c880848013024400480610b72005c0098a4d02621ce488940918012018400984be8013002403cd13300d500260358033065e01ac01985d5014e13f434c809100f201ac0198017044a0cf400481c71a190026035803300c2005c00c81030002027400440a780d6006400b810300c200cc04880a70aba13c2053c01302fe1664497409180d600cc47a407980f2005a035c06b014e02440728061002e004c2aa82bf11a60212053c09100d6005c00c81030b5e000400983c505f2139c2ef87c10e7a1acc73f866b0236141405a82050e820564052c47506a5027e1e28019002e040c29a81b30baa38cc81e8e7f095a174c2924097854205f41f285af078a1b6c23a83a0812301ac00b80610b72139c0b88b0e80d700744924061814e139c00c80170206004c3764059803205ba023c3b70d49005e000801701ca025c04880c5008e0f3c0188507002601ac02c8fa900c10166864805907f5025e018801701ca0a1402380c5012e166c4c740978b72141c00985dd0f921e044bc83cf012d011e0188507002e03940008013008e024419e8979227e258a023c0310a0e25e400b80e5008e0afc01882850b6203140008013131e261c1869133204a1ef43df899116f219943f887530d46226c8b08983025e0ddc6cb8e2f011e02944b1409181620b6c33a8e3480c3004c8ac4017803a005a02cc3ad12b1005e01888d68003027c06a80b70002005c03080911016016400983bf0eed018602c80610032273a02cc019016e040c8208058816f00c40308970813f01844e64091955a018600980c3061e0182044c0130961018606180890122027c05b80131f921fec3da80610bbd027e06185b900263f243fd87b50ae1024647480898002036c1f080190d16024408180c307b2005c17780130b5e04fc6f58fff076e3ce43cb867f091607b404f9073028e1fec61387b50bbe136c0fe8d13044e022206dc0910186000400b801301b63f243fe87811016) (ReplayFast.packedGroup 6 0xce016903f09e6012c03384f309ea00b41e882cd1de23be40898f07008e3f3405581110216020405a8033045e08dc111809518e62d5c63a8c790187097413283351fa9025627a849314860a1c5594033859a3bc4783810b0222044c5fa8bf90066126c04a8c24816b11644108b411d9e19148bf865f016902067838c2318fe327406180811041030e7838033093635ac04ac26917a61b72040cecf1c1e15242a890e3018d019e01685c9059a35940898111021613cc27a83d1184e320c64f806708b235b4375871480cf00cc24d8d7304d2344c10a822f1a422f046b640339562033451f402d811a00b42c580330096019c166868b0102359424a84971ae609b464140818bc600b2019c4f30065019e166868b011a354202ec5591e5900b6166868b011a35445d380670102350c0168d6502260172016cd43174e0b34124802d00bb309c10f8d21201a01741a2834b1cc61af4764402d81ca00b2040c067011a0b343458d511f9a011c168824901ca02046b28095005b0434083802c812b0b3434582d1008e3f340468067010235446b28c2708ae158400e8095197e15ac2ac80c481030d643458113021613d4040843f018602542b08559197e03161a08296812b41841a083730aa20602040ce2907ce3ef41c14067811a0b343458d510156092467380671a860cdc062810b1e61019e0728191184e044c08681071aca00b66418c9f005a125c04080950e621e1c30b8d6d098a019a062c2cd0d16339c0468d5101563f340238337022613d461386f7018a35b422c85610ab205441b98a2c819f11b479640b985222c62046c56b0ac2023401d842f1da63882046c08d019e0b342b080b9085e3dd411f408d89e617942b0808c819f2d8c2b080cf01a315ac21640cf8be60162065c52d024502ae023807909e605ac02380ab16c601e2064c2b312f625d2055c2cd008e032403c84f3015615842b58e9f047e10ca064c04700f213cc02380790ce63d543158e20816f0e5c13e4089816e20244f48c5880bf017c04440c799ca063465e40c599ce063465f40c3903e1bdc8da40c18c560d3205cc4f301562d8c08b820d00e502de40480b708ae112463240b798ba11446ec40299fbe10bc34680288167161479d40738b4243d47f2858b1fc101ae2ac8b128087010c2ac8a06809702c458680b7165a01ac1d980b31652012c524837d18be101c57c83df03a62ada035c9ff01622c341dc806b003202dc596807300f240142ac8fb515f22ca400d8b24809702c4586806b0b960cdc02581a709f102de03580b11f8a2c32058c0b3165227fc039807900d602c45248fbd20ae006404f8b248167156403540b18c0201aa039c56d00d5005e0ee8018802b005400b88f50c0223a200bc073002e235a039c073016e02cc4928369016220e449940b3816224cc0399133016502de097903d11d102ce00a8fc5126e0ee4497801b18be2472039c073003102c62ac8014815f15b403c40ad9db23c5c1f785130b9606d42d18235207e3b0c2798b3f17b6204c2a5865920ee2bcc84a9016814f2fac412404b87c21e0c2e587d702160cda00ec5cb066d004e548801d0ada15844b18a8d014e284c4de801d015a04bc098804b002502b64de80ad14fa007441c83691f7a004a056c01d076e126462f8a95053629e2054cb6303cd029e00e8601137902867de8018813f0da40988838813b3364680818f1ba9026e65a8c0b032632ba04bce49094502460b08163146502265bf8b41031a2e12033c4c91ab9006600c8067144e18044ee408585a20ed41234001800204b203cc001044101ae0008b2a80cf2774009c00115ca1564000801315ce0f6c033897915ca1694570816116921d1c393806b078a3fec5bc8fb515ba469c0bc86c10e162b1c35683c505ce339c19980a480d7004c5739019158e01ac8028ad080d7004c573806712f20f6c5a48df50eee01ac0bb891480d70004572806b15a216945c3801315ce07248f58a9b0cfe04d2035c01315ce1bec033897900d62b841e290411f6a2b6c5e38adc802700040338ae50b4a17247fd801315c238cc82b88830a1501be1b1815f079a0b0406081ca80270004572849915a2019c4bc83c509062b1c1b1855715360f345a487491bea1d6c3bb817514e23f3448a82c10182004c19283890d820a3c33c882680d700042ac8ae480cf00042b68ae480c3333466b844b19a501662d1826e809b0fb47c2404b8b4a2eea023c0010ada04b2021c001141500ce2d090ae806312cc7ba401d80022a4a00cc00115c9005e000856d12690056000893480270b041e58bef179900462b68009800224d407b8001800200c42834001800200244ee40018086005400b8013002200240008033115a06fc00c8859135500660048a06802b004c00880150b5a000400c83df07720b3c23a84048033005c02180190026002402585df003a202c023877680971ef43e48df50f0242ec40589e0808f004c06740338026028200bc033226600440008009002e011c70a8a06808f004401980190086002400e83ad10160da43bb89ab0d661fc48be86c10a0a000400980150b723f5c33c8245079e44bc2e680bf02b238ac10290fb0169005e01980190026004400a80010512010c2dc8009002e034c1c9801d075a202c1b48fd70efe1ed42ef89bd03d6132c6534017802e)) (q (ReplayFast.packedGroup 6 0x5840c5802b003603540958189018606140a88047085232c2095c02d00362c6206ac535021a00b406a801b163204cc1af801b001206244f040d58036274a016c535021a0444099802d056a04ac06a840e8223023c09b8535021b04cc0c59057208238cc5bc903d054e10d4088810d0f0a11143788066826f00ac4d5413581ae33f2099c10b001104c609880d101be3182098cc6701ca376a089cc2b1aaa035c6b0410b8ada040a015c113001200b4097810b1e62076c05e802a825f0074004412d95de02e45878b1302862c62015c5cb036a168c7da87050e061c84356802b0fd904ae1d789bc825335546b480d11ac104967ba905b023d045e08b81251a9a03446ac412581c6036c6a4412381ae315a090cd3b1a72034c69f411b9d2a1be2079c07d01e504666dc8dbd01ae313208bcd571a96034c6b1411598d6035c6f1411396c60022009c0bd0025041e04f853c820701e4083810300360ee42d687e50b25041e03c81030fca0b74820894c8207002403c808f0fca43ec0fb8103130e006403c87e512c607ac1618d04820742a403f807921f6023c3f281f7130e006409c896281ff018461040fb8dee306a05ac0c912f602d2043c08701f503f607e8c1d1846034c60f40fd81fa353406b8d5881fb03840088d4881f712a424640f98aa2002207bc4f5001103be001843281333cb48ad811c8127350c613819119cd006e004918b0d463e442ac808f04a23f142b0801b005a0ad400980190ada1b9c11d809901262cbc5268b350d8e18d204ccaff13062c14519816101dd024e1d8809314b202644cc409381ee024c52840f78d8e009200dc009059e15642b685611f8a023c7c88abd12e22ae4560801900362a8a07ac5610ad63f7a077c32b200e0d1a076c0611815004622c801081d713ac00840e989ba0042072c4570021038e22a801081c3114c00840df88a2004206dc44f0021035e226801081a7112c00840d188920042066c45b002102261718088814f3dd405340cb8342032a063c54d025502be1948008813b13642bd84d481330b841af815f0262295c195408d8ad60022042c5610bca178c7b74069a3da1564802818480c301a4008405d8b42002202cc00100c213d4066805d000215b41e1805900c2000438180cd09ea3f34042852f21c63bfa042c3c31f6a00047de83c300b2000403084f3019a1c0c378807901a213d40578109010a00447e6802d018e027404c808c813b031c000806109e601e4068805907861c0c27a80cd015e02140088fcd005a034c074808d8ab2061404e808d01ae32dc2258cb881af011c0c78cdb07e633aa04ec09d011a34bc65e83f3008d034e345808d01a602e406ac3690031034e00b8cbe811b023400840d180b20f0c03080010e0a19b42f184f3019a00b4087827b021238a40eb83e7034a15640288be50a6d02be01d80ae80a301448458e8f0305033606680c7000201842798059005a0f0c2f187050e0619943368023011616542918e95083a143409381af013601e2066c5590001031e02c83c308e9022e441848d01160452042c085000101ee003800f00f500ce0198010818b0a8c0b08e4480c30f0c02c847500023ef43dc856d0fca01e42ac8fdd21961bc40168fcd01a20184720856b1e5a30da030c18b02a201842b5801080c3005c03040c1947a058458940af9e12030421840a98b460022050c0111056355204fc439002100ce0199059189e11446e0408986e64522037c37303520c72036c06d0021019e2428089002100de2108011802200241288009016200dc047806f077244cc0a88c5f0ab2019a047cfbd001101be058898a806f00240088499200a01bc2ac91ed16422bd427886c7004a00dc71b83df093900de01b8a4280230044583406f80222c1c03791ed00120edc2d28a43124e023c04f82491c9a03843188ab2813f2a0404f8fb11565027e004806f124e47b45218b1b09321c34590408f80de249c8f68a431636002424c8b211f2a023c270406f801215b44c591ed093215641db8fb3200a1a2c71b8185145a339a008c9f9013e2acc00880090c1e0044004856d0142079c03780788143002482380a1002200240c48af513f23f342b680a91502262c52183af06c6103a050c09f15660ae454080091f9a27e204fc01107da002428f89f880232c8400480af018a27e404f80091bd6249c5408a430022262c0ca80a0818b002430089f881871584004409f8012027c27980af0011027e00480b10ab23ef400e898b163e2b545218561013d02f62ac8008816315b400440af815e27e40508561079e2de430086a3148602c458e859d02621e84823409f813e2c72006c43d0bfe17f4728800d001e457a04dccb5097a026a05ac3651585018605a8060814b0fa405240b5816a33542248cce816b113c22a8cca80df062457a8a4300de0052055c55b00110256289800880af3b6402b8f16811b10ac40e868c8013000400440818ac210ba033c185052e28b465740598b460002023c11913a500ce6e18dcb089a314a016c001005a19e401980bd005a3f341668816806700b405582cd05a200cc05c82a3086e0db42b585591c6e391403681610a122d22019c02d0cf2209c3688058805b00b401984db207d00ce04682cd006635446a58ef1022613d47838c1d1a9a2e5411782370446342469c80c31a39) (ReplayFast.packedGroup 6 0x8c0bf40278002009c01a8101006e030c7ba8116806f000406180b31c62006c31086f702fe0d5405880bd00fe01e402581651ebe0ab403a4027804e000403380238c5605d2010c0e101b6301200ec94b0332279a00cc1510135004e03d8cbc8003050407b80010032217c09b40018032008401180f70036000431d8e6904f2004a000c0210032006c07b80230282012c00e803d006e0004026803f0296025c04e404d8042006c07b80230282012c00e8019007a00dc00081ad029602740698d29043a34745f182291a1100de01b86f701f900de089812306c2468424d8138803300840a080951c92396c1f68059015e006407b804d0152055c1cd885d1df6007400d85470162040c1b480fd0242042478982a8803b05040258167090e007451e85c50362008433c80f709b600dc01e80bd1626027c26887990186012c58780f50b3a14045f38772807b008c07b805a806f00f40a080f71cb2059c011801b01f2029c19d8036807b050407b8e5902ce03dc589809f0046006c0388c7b1a56342c125805914f900de1278a7c804302f407b80370282008c00d80c3004100de00d80f7007a021c02a80fd021200dc140820b01b100de0438055007a03dc07e8167028203dc01b8053018603d2029c109010e015441740378212021c02a882f006e042407b80d3007a051c64e4037806e006c08482ad00a6021c02a8081007a03dc8d18d3b035a3e946958d590452342a01bc08700aa00f40a0804b01ee03f4084882f006e030c55c4081807a022c0508103028203dc72c801b010200ec0a24081828203dc040808a8143008c0a080f70036054c0558021885a10bc2fb85f5000e1434010408b810e00f407b80a100ab008c07b8054810f03dc0a08087012a00f4025808b004603dc00d80bd00e1022e011814b01ee03f409e81090116027663d849b1a91022e0698147193101ee65c80d3196d00fe0a58d6101a6355201ec03d0c7a05dc320801b007e042415681670282012c07b80c3017a02c4081807b00a2059403a403f807a190431f8167028203dc00d808701861bdc01f80f50f1500860ad80bf000a000c24680210b29021e2f980c3085900f607b803c8027093c009407581b22ab45608a1d157a477455c4063817a030201fc0c30dee39ac08981231a76468406b80fa807b050404e8655004f187c0ba402382b602fc07b8023010e17f401380bd0879009e01181410036043c045802701ee03f437886fe804702f4051802301ee00f4061886f083900f605880f7021e028c35d80230b22041408180c30dee1bc404d803f007a049c0a7807503761a7c10c83191e46018a051c0230b22009c08780f701fa150421e8e510bfe003c061850c807f030c05e8591010a107404d40238b2a008c332801b0b2a008c05d80a3007e2e3c5c4824d002502ee061814d003616541ce83a9037206cc0a080bb04ee06dc058814f02b207ec37b839d074e117a0a6c01b0b2a0e741d481b90366050405d8277036e009c31181f10c5a05340de80b102b303dc2ca8027021e050402f80fc829b054c0a64027828203dc00d87cf1eea396402082a50bea0564043815b0a4216540d9839d0752009c13b8d9c832b338c0ca8ce08333058c0af89a8832f00dc517419581a2337a0c5cccf019a300202fc05f00f1060e0c18cd68313304460680e31825060e66980d31999060600d8f2b084e047207acb0f006e012a004c0f5001101a6034800880a301440044085810a00220bfca41001105f67ed800881030204004407380e60022059c0b300110136026800882f7126400441799dfa00220bbc827001105d67a1800882e7478c004400b801600220b8c663001105be71c800882d7462c00441699f1e00220b3c30100110596798800882bb076c004415b8bc600220acc59f001104b62e580088217179c00440bf8bca002205cc5a5001102b6074804a813b025478d409781a6468204ac0590e41022e32d808a80d7002481f80090b4218ec04b401d815a030c004810b001201ac0048b190b86025405c8b0f0a6a140409683e7190238a40ac80bf011a027c29e87ad0e52007426d809c82a7158c00440ad815a00220a5cd6b18fe126c6a640758b2a149403a40c99036002205ac0b50191016e32280559c8e006c02a805a823f006c01d811e8263034460740eb81d6005208ac1310229047e020811e8293438c77b4147899e35440698d6c828b01b460a8c23045230620a1cce119ca034c66f41239b9e048c6e44119803601fa089c11907e6044a08cc1190286468406b8c18828736ac8d18dbc816b0db405a413f9b56310c0708dae800304fc3788000828313cc004413f88d203dc09ecd4f1ad6034c6ad413b8036047a075c0eb009504e65fb80d7191504360868db4822b04546ef41379e86000427e410d9892035c6dd40019e860002021cc1d01be352200dc08f003602f4086401b8036010a095cc1d01c6308a088cc0701b6300a083ccbb197a03345fd40d5820e035407280e318a9041e6e18c530022374206acc4f019a3712023ccff01ca33ea00dc08f003500b6004802d0be615ac6208432805b15ac21e402b8dee14a200dc0c3005600b429a810d001204442b5801b0266011c1ed81610b82431c06a8501026605842e0868f0e8e1c9c08340d586d62b32015c02d0a6a043400481330222))) (q (q (ReplayFast.packedGroup 6 0x6c04680bd00121fcc0588079018600ec0da812d001900ee1a9803181222bfc0af8a50805702342a480088047023405e80090fde3cac05880c3017202fc87181810111006e05e801b011a1aec004401b8012001404680bd0186006c023815b017e2e14006401d810a049c80b811a8037002405e80ce8013023403a8009000a065401886eb00ea00240588079017a00ec01f8023008600f400d83530039006e0468005003202f413980410162030c5f1866f0056061c1b6801a808300cc08a83f300a500f637586f1000a002c01e40238032023405e8041004609ca020c0b100f20234061816102c6010402181971499010e03a812e808300c437586f1001205b40be403f80621bc45bc403d807a14e46e0818f199500f66e3818f19a100ee03a812f016201e400c8062806301d4002808d022d00b60c78142801301d40044029817e056c05e80c300f50026058808d0012003e007807c8037332466280d1198d003e00c808d004500260588079000a0234004801b0276047404180430c0d002e05880c3011e2de40a84009816201e404680eb01fe0052002c029011a02f405880c300120cec01f8005001600b4026800e805b01e482d809a801f002405f815b005202f406184a50b2a003c003850d202e1a5c37c400f801200a40ad80bf094a165406180b1017a0234002800b007e000421985f70a1a003c03b80218136040a005c0bf02b62314219842f0bee12940244005801202fc0ad8029011a02f4061800507ce0764005804b094a01ea005c0bf02b602340618e6b0c4212942ca886b08390016004815b0002023405e80b1018600140208c4a800b02c404680090002056c0058029007e030c0188d97067600842a28019017a00b401d800500062ff406e403b801202fc04680bd0162030c219868d085e1be4252852715e63b6402b869c805b37e40b2815d02e20e7c05b8bfd0e2623dc16980b5027d002e01d804e801302c405e802d007a04b4004800b00832ff40eb81d907d64332005c0c3016202f40468029005a002c01e812d008200240108545003210cc3468fdf085e0c740228055213e1aa405b82d901e6005202ac077016a01aa022c05d0bee04b425584b7070e107428683eb222e075a005c12d0a8a01147978e7908663f7c2fb800b1eda12da005c05d1e22002c1cb90a102d2054201ec02d025a0104046803c8083023406180551cd500f609683e7004a0762016c009005a010401d847301ce0052016c08d018600b2004c08d001100b67ef868d02e900a601480b104d602340618545017a06d40c2839d074e0c5c5c28b7f171225dc5c84029873a06d404680c3017a02c401688c5005100b61ce83a3074e0d44373817c804302f4061802c8033023405e80c3004200f4040811900c201a400c808d00ce011a040c021017a023435d4067804204640308069003202c405e8103011a030c0b5808f0de203540c7819100ce33cc03fcc0101c6301a033c7851ca1008608c80610032008403f806680e301c467c8135182101c603880df01ca33da010c02100ff1bc40b54021811a030c2a2811900c201a400c80b1017a040c01080451e5e10cc37c807f200a05ec293407f82a23a9c1d982e480db005c01a406981620234034807f003601f2034c0b100d2006404680bd018601fc036801b02a2022402e810b025a3e440c240198772006405e80b1080e317c1f0818480eb0004064406d817a02c4542836f030900660588103011a030c036800107be4004203807d07660062036c06d0dce05aa036c16f000202c405e8103011a05cc036868b01260314076801480db0004030c08d016201f2013c09f00c2307a010c027004101ae036806b1b9603346e6406b81c2037c6e84027804e33cc0c6819301be33c2013c02100da33cc0c78c1301b6303a012c0bd004d0086012802119aa037c66b40278162030c0398075010e151401380810a1e1a3402e806a811301e40758606804f022406180730a9201d404387d3004e040a044c0c301e201ca043c545019639741de808881030dcc18e407b8b2a1fb406386f88043009401080cd19a501d605e807b016601d203dc0730186017421780b117f901d603a8073018602c45fe84c080eb01cc06180411eea10cc2fb841d017a01ec25b812d00e901ee0da807581620612039c549022d00d601a8182808f06240238011019a33e2038c131181901b66298c5101b63152035c8c500b704b408540538002006c029810c8087010c06880e5183d016628a805580ba042a029c05301a203946234053988a037c6d9403f817e056c7b580450a5a12cc25281550b2a17dc01f812701561432026c6f1026d012e05f815b085e10b400285f70bea44ec7cf403f808a049c3f58eaa807b394421e85f301dd00de728843d001e23e201ac03501b6038c665403599aa0344667402780da005c012c1111809008e0138001003602f404c80c30252045c37b8023015a000400d8d4b1a5a34f41f980f48047000400d80bd0132009c08b86eb004a1bdc094805d208201ac0bc80231aca34b469e870b2309009e00080098186006c0048124804727cc000801b017a0264074804b004e002409481170dee4682004c00100ba05e400d80bd0132030c08f80090866008c03940278002006c20f80d10252045c8d186f71a75008e00080b3004e) (ReplayFast.packedGroup 4 0x92000c00500021bd40ba4001818602c405e808d02b602fc0008005019e001c7288003087a17cc21980370dee129c0088594800f3944001800d037206cc0db805f21c6007a000c0010186023400286f700c203f437a833b02e9001604680bd0162030c002800900360004007801900220054244802101fa0524009801d005e386c003803900a2067403780170205007606180b1011a006400d8001001e001401080fd02920072010c0bd011a006405880c3019e152472890e3004100465d08b9501a600445cd80cf1681005600780090036056c02e808d017a030c2ca8029002a00dc00ec00f000a02340588121002600b40814019801240ec00d40158036056c004805d0b2a003c05e80c30039003e00d800f017a023435d8019000209cc0588103004e005200dc0b10206002402e80bd004602c400d805b0309006e00d802b0c82023400280091e360162015c01b0dd61bc4004802b069e0e647b8402b80361bc400483971ee1008e011800f811a02c40074023817a023400d86bb000a008c01980710322063c6798c0301a23002011c01b0de2002a00dc08d000a006c0588073020600f4023401b800a023405e80cf022d0026002808d017a02c403c80090056006c01d80bf0046033c01ec0d5032204ac610403b8012023405e85110056)) (q (ReplayFast.packedGroup 2 0x30c099808f02ea002c5bc8003002e189c74f81068007001437a8b790016023c09980010dee023405e80c30006001c067806c800f001c00b807e800f019407280170315000e0998001025e000c00286f516f2002c04780a900021bbc37b808d017a030c00b803519661fcc05280308007000400286f7011a) (ReplayFast.packedGroup 0 0x2001437a86f7011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27422 : (runProg 6 (evenMask 217) (s27422,get4 s27422 0) p27422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h56 h80 h103 h108 h120 h124 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27422 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3983,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z941 20),(R Z5164 u14 14),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1637,Z6754,Z1637,Z1637⟩,(R u113 Z2513 113)⟩,⟨⟨(R u1 Z195 1),Z4495,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5469 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1863,(R (R Z6941 u16 16) u80 80),Z1863,Z1863⟩,Z2828⟩,⟨⟨Z380,Z4812,Z380,Z380⟩,⟨Z1331,Z5697,Z1331,Z1331⟩,⟨(R u45 Z2084 45),(R Z7387 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z559,Z4996,Z559,Z559⟩,⟨(R u124 Z1458 124),(R Z6229 u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z7490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z4087,Z35,Z35⟩,⟨(R u20 Z998 20),Z5235,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1723,(R (R Z6785 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2551 113)⟩,⟨⟨Z284,(R (R Z4576 u56 56) u120 120),Z284,Z284⟩,⟨Z1190,Z5523,Z1190,Z1190⟩,⟨Z1948,(R (R Z7080 u16 16) u80 80),Z1948,Z1948⟩,(R Z2942 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z5785 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u108 Z2164 108),(R (R Z7419 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3318⟩,⟨⟨(R u108 Z595 108),(R Z5061 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z7582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5271,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R Z6817 u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2605 113)⟩,⟨⟨Z308,(R (R Z4694 u56 56) u120 120),Z308,Z308⟩,⟨Z1209,(R (R Z5583 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1974,(R (R Z7200 u16 16) u80 80),Z1974,Z1974⟩,Z2999⟩,⟨⟨Z498,(R Z4909 u14 14),Z498,Z498⟩,⟨Z1395,(R (R Z5970 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u108 Z2217 108),(R (R Z7439 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3439⟩,⟨⟨(R Z719 u80 80),(R Z5102 u14 14),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z6394,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z7688,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,Z5424,Z1125,Z1125⟩,⟨(R u108 Z1846 108),(R Z6847 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z351 u103 103),(R Z4755 u14 14),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2034 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3044⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨(R u20 Z1418 20),Z6058,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5127 u14 14),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z6510,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u44 44),Z7770,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R Z5182 u14 14),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6761,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u65 Z232 65),Z4519,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5480,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z6958 u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z386,Z4819,Z386,Z386⟩,⟨Z1343,Z5718,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3211⟩,⟨⟨Z563,Z5011,Z563,Z563⟩,⟨(R u29 Z1470 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z7506,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1002 20),Z5246,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1736,(R (R Z6791 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2555 113)⟩,⟨⟨Z288,Z4599,Z288,Z288⟩,⟨Z1195,Z5535,Z1195,Z1195⟩,⟨Z1954,(R Z7117 u128 128),Z1954,Z1954⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z446 65),Z4869,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5803 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u108 Z2175 108),(R (R Z7424 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3335⟩,⟨⟨(R u108 Z606 108),(R Z5067 u14 14),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1496 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7633,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4207,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5281 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1819,Z6821,Z1819,Z1819⟩,(R u113 Z2615 113)⟩,⟨⟨(R u39 Z315 39),(R (R Z4718 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u20 Z1218 20),Z5597,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1984 39),Z7240,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z503,(R Z4914 u14 14),Z503,Z503⟩,⟨Z1402,Z5986,Z1402,Z1402⟩,⟨(R u108 Z2224 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3464⟩,⟨⟨Z724,(R Z5108 u14 14),Z724,Z724⟩,⟨(R u29 Z1554 29),Z6426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z7696 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3764⟩⟩,⟨⟨⟨Z159,(R (R Z4405 u56 56) u120 120),Z159,Z159⟩,⟨Z1134,Z5432,Z1134,Z1134⟩,⟨Z1851,Z6857,Z1851,Z1851⟩,(R Z2757 u56 56)⟩,⟨⟨Z356,(R (R (R Z4764 u14 14) u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1292 93),Z5653,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,(R (R Z7305 u16 16) u80 80),Z2041,Z2041⟩,(R u124 Z3082 124)⟩,⟨⟨Z539,Z4967,Z539,Z539⟩,⟨Z1425,Z6078,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3570⟩,⟨⟨Z883,(R (R (R Z5134 u14 14) u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1592 93),Z6538,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2492 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4033 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z990 20),Z5215,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6771,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2525 49)⟩,⟨⟨Z263,(R (R Z4538 u56 56) u120 120),Z263,Z263⟩,⟨Z1174,(R (R Z5495 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1925,Z7057,Z1925,Z1925⟩,(R u49 Z2895 49)⟩,⟨⟨Z395,Z4826,Z395,Z395⟩,⟨Z1349,Z5737,Z1349,Z1349⟩,⟨Z2144,(R (R Z7406 u16 16) u80 80),Z2144,Z2144⟩,Z3235⟩,⟨⟨Z573,(R (R Z5038 u56 56) u120 120),Z573,Z573⟩,⟨(R u29 Z1476 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),Z7527,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4147 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1006 20),Z5251,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1761,Z6795,Z1761,Z1761⟩,(R u49 Z2576 49)⟩,⟨⟨Z293,(R (R Z4608 u56 56) u120 120),Z293,Z293⟩,⟨Z1199,Z5542,Z1199,Z1199⟩,⟨Z1962,Z7177,Z1962,Z1962⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z475,Z4888,Z475,Z475⟩,⟨Z1384,Z5842,Z1384,Z1384⟩,⟨Z2182,(R (R Z7429 u16 16) u80 80),Z2182,Z2182⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5089 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6353,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7642 u128 128),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4227,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z5299 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1825,Z6830,Z1825,Z1825⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z331,Z4734,Z331,Z331⟩,⟨Z1241,(R (R Z5604 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u39 Z1998 39),Z7255,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z508,Z4924,Z508,Z508⟩,⟨Z1409,Z6006,Z1409,Z1409⟩,⟨(R u108 Z2269 108),(R (R Z7449 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3527⟩,⟨⟨(R Z748 u16 16),(R Z5115 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z6454,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z7706,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3794⟩⟩,⟨⟨⟨Z178,Z4432,Z178,Z178⟩,⟨Z1139,(R (R Z5439 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u108 Z1855 108),(R Z6916 u128 128),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 Z2778 126)⟩,⟨⟨Z366,Z4772,Z366,Z366⟩,⟨Z1309,Z5662,Z1309,Z1309⟩,⟨Z2069,Z7344,Z2069,Z2069⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z546,(R (R Z4975 u56 56) u120 120),Z546,Z546⟩,⟨Z1442,Z6107,Z1442,Z1442⟩,⟨(R u108 Z2290 108),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3589⟩,⟨⟨Z927,(R Z5142 u14 14),Z927,Z927⟩,⟨Z1606,Z6606,Z1606,Z1606⟩,(R u49 Z2505 49),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z994 20),Z5229,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6781 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2531 49)⟩,⟨⟨Z276,Z4555,Z276,Z276⟩,⟨Z1180,Z5515,Z1180,Z1180⟩,⟨Z1940,(R (R Z7072 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2928 113)⟩,⟨⟨Z402,Z4838,Z402,Z402⟩,⟨Z1355,(R (R Z5749 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2158 u44 44),(R (R Z7411 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5053 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z7572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z5261,Z1042,Z1042⟩,⟨(R u39 Z1770 39),Z6807,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2587 49)⟩,⟨⟨Z297,Z4671,Z297,Z297⟩,⟨Z1203,(R (R Z5568 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1969,(R (R Z7193 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z2988 124)⟩,⟨⟨Z491,(R Z4904 u14 14),Z491,Z491⟩,⟨Z1390,(R (R Z5859 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2209,(R (R Z7434 u16 16) u80 80),Z2209,Z2209⟩,Z3415⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5095 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6366,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2385 45),(R Z7651 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4240 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,(R (R Z5309 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1834,Z6839,Z1834,Z1834⟩,(R u113 Z2708 113)⟩,⟨⟨Z347,Z4750,Z347,Z347⟩,⟨(R Z1251 u120 120),Z5619,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2002 39),(R Z7282 u128 128),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z512,Z4953,Z512,Z512⟩,⟨Z1413,(R (R Z6043 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3536⟩,⟨⟨(R Z773 u80 80),(R Z5120 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),Z6477,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7735,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3814⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4455 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1144,(R (R Z5450 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u108 Z1859 108),(R (R Z6935 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2787⟩,⟨⟨(R Z375 u16 16),Z4802,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,(R (R Z5676 u56 56) u120 120),Z1327,Z1327⟩,⟨(R (R Z2079 u103 103) u120 120),Z7354,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z555,(R (R Z4987 u56 56) u120 120),Z555,Z555⟩,⟨(R u124 Z1449 124),Z6126,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2302 45),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3615⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5153 u14 14) u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1629 u16 16),(R (R Z6733 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2509 113),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z5172 u14 14),Z979,Z979⟩,⟨(R Z1653 u80 80),Z6755,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4498 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨(R u108 Z1864 108),(R (R Z6942 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2831⟩,⟨⟨Z382,Z4813,Z382,Z382⟩,⟨Z1333,(R (R Z5698 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u109 Z2110 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z560,(R (R Z4998 u56 56) u120 120),Z560,Z560⟩,⟨(R Z1460 u84 84),(R Z6231 u128 128),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z7495,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4106 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z5236,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1729,(R (R Z6787 u16 16) u80 80),Z1729,Z1729⟩,(R u113 Z2552 113)⟩,⟨⟨Z285,Z4587,Z285,Z285⟩,⟨Z1191,(R (R Z5528 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1949,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1949,Z1949⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5796,Z1360,Z1360⟩,⟨(R u108 Z2165 108),(R (R Z7421 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3325⟩,⟨⟨Z599,(R Z5062 u14 14),Z599,Z599⟩,⟨(R u93 Z1491 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7588,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4175 u14 14) u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z6818,Z1815,Z1815⟩,(R u113 Z2612 113)⟩,⟨⟨(R u39 Z309 39),(R (R Z4695 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u20 Z1212 20),Z5587,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1975,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1975,Z1975⟩,Z3011⟩,⟨⟨Z499,(R Z4910 u14 14),Z499,Z499⟩,⟨Z1396,Z5974,Z1396,Z1396⟩,⟨(R u108 Z2219 108),(R (R Z7440 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3460⟩,⟨⟨(R Z720 u80 80),(R Z5103 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6402,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7689,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3761⟩⟩,⟨⟨⟨Z139,Z4343,Z139,Z139⟩,⟨Z1131,(R (R Z5427 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1847,Z6848,Z1847,Z1847⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z352 u103 103),(R Z4756 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z5642,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),(R (R Z7299 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3045⟩,⟨⟨Z522,(R (R Z4962 u56 56) u120 120),Z522,Z522⟩,⟨Z1419,Z6062,Z1419,Z1419⟩,⟨(R u108 Z2281 108),(R (R Z7462 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5129 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z6518,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2466 108),(R Z7775 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R (R Z5183 u14 14) u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6764 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z233 65),Z4527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1169,Z5488,Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z6983,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z389,Z4820,Z389,Z389⟩,⟨Z1344,Z5719,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3216⟩,⟨⟨Z565,(R (R Z5017 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1473 29),(R (R Z6295 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z7511 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4123 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1003 20),Z5247,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1737,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1737,Z1737⟩,(R u113 Z2556 113)⟩,⟨⟨Z289,Z4603,Z289,Z289⟩,⟨Z1196,Z5536,Z1196,Z1196⟩,⟨Z1957,Z7137,Z1957,Z1957⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u65 Z447 65),(R (R Z4872 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5807 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2176 108),(R (R Z7425 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3339⟩,⟨⟨(R u108 Z607 108),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6342 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2362 109),Z7634,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4215,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5284,Z1107,Z1107⟩,⟨Z1821,Z6823,Z1821,Z1821⟩,(R u113 Z2616 113)⟩,⟨⟨Z317,(R (R Z4719 u56 56) u120 120),Z317,Z317⟩,⟨Z1229,Z5599,Z1229,Z1229⟩,⟨(R u39 Z1987 39),Z7248,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z504,(R Z4915 u14 14),Z504,Z504⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u108 Z2225 108),(R (R Z7445 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3465⟩,⟨⟨(R Z745 u16 16),(R Z5109 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z6430,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z7697,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3765⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4406 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1135,Z5434,Z1135,Z1135⟩,⟨(R u108 Z1852 108),(R Z6862 u128 128),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 Z2768 126)⟩,⟨⟨Z357,(R Z4767 u14 14),Z357,Z357⟩,⟨(R u93 Z1293 93),Z5654,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2043,Z2043⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z543,Z4968,Z543,Z543⟩,⟨(R u20 Z1427 20),Z6082,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z7474 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3572⟩,⟨⟨(R u20 Z894 20),(R Z5137 u14 14),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),Z6546,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2493 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4034 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z991 20),(R (R Z5218 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6773,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z269 u14 14),(R (R Z4539 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1175,(R (R Z5499 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1931,Z7060,Z1931,Z1931⟩,(R u49 Z2907 49)⟩,⟨⟨Z398,Z4827,Z398,Z398⟩,⟨Z1350,(R (R Z5739 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2145,(R (R Z7407 u16 16) u80 80),Z2145,Z2145⟩,Z3237⟩,⟨⟨Z579,(R (R Z5043 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R Z7556 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1007 20),(R (R Z5254 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1762,Z6800,Z1762,Z1762⟩,(R u49 Z2578 49)⟩,⟨⟨Z294,Z4619,Z294,Z294⟩,⟨Z1200,(R (R Z5547 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1963,Z7180,Z1963,Z1963⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z483,(R (R Z4890 u56 56) u120 120),Z483,Z483⟩,⟨Z1385,(R (R Z5843 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2187,(R (R Z7430 u16 16) u80 80),Z2187,Z2187⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5090 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z6354,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z7643,Z2382,Z2382⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4235,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,Z5302,Z1116,Z1116⟩,⟨Z1828,Z6831,Z1828,Z1828⟩,(R u124 Z2662 124)⟩,⟨⟨Z334,Z4737,Z334,Z334⟩,⟨(R Z1248 u84 84),Z5607,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u39 Z1999 39),Z7257,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z509,Z4926,Z509,Z509⟩,⟨Z1410,Z6014,Z1410,Z1410⟩,⟨(R u108 Z2270 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3528⟩,⟨⟨Z750,(R Z5116 u14 14),Z750,Z750⟩,⟨(R u29 Z1565 29),Z6462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2433 u103 103),(R Z7711 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3799⟩⟩,⟨⟨⟨Z180,Z4435,Z180,Z180⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨Z1856,(R (R Z6932 u16 16) u80 80),Z1856,Z1856⟩,Z2779⟩,⟨⟨Z369,Z4773,Z369,Z369⟩,⟨Z1321,Z5666,Z1321,Z1321⟩,⟨Z2071,Z7345,Z2071,Z2071⟩,(R u124 Z3093 124)⟩,⟨⟨Z550,Z4979,Z550,Z550⟩,⟨(R u124 Z1443 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3591⟩,⟨⟨Z929,(R (R (R Z5144 u14 14) u56 56) u120 120),Z929,Z929⟩,⟨Z1624,Z6658,Z1624,Z1624⟩,(R u113 Z2506 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4050 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z5230,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2532 49)⟩,⟨⟨Z277,Z4556,Z277,Z277⟩,⟨Z1181,(R (R Z5517 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1943,(R (R Z7074 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z403 u80 80),Z4840,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1356,(R (R Z5757 u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2159 u44 44),(R (R Z7412 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5058 u14 14),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z7577 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4163 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z6808,Z1799,Z1799⟩,(R u113 Z2602 113)⟩,⟨⟨Z298,(R (R Z4679 u56 56) u120 120),Z298,Z298⟩,⟨Z1204,Z5571,Z1204,Z1204⟩,⟨Z1971,(R (R Z7194 u16 16) u80 80),Z1971,Z1971⟩,(R u126 Z2989 126)⟩,⟨⟨Z492,(R Z4906 u14 14),Z492,Z492⟩,⟨Z1391,(R (R Z5865 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2210 u44 44),(R (R Z7435 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3417⟩,⟨⟨Z714,(R Z5096 u14 14),Z714,Z714⟩,⟨(R u93 Z1531 93),Z6378,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z7652,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4251,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,Z5419,Z1121,Z1121⟩,⟨Z1837,Z6840,Z1837,Z1837⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z348 u103 103),(R Z4751 u14 14),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5621 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2030,(R (R Z7295 u16 16) u80 80),Z2030,Z2030⟩,(R u124 Z3035 124)⟩,⟨⟨Z513,Z4954,Z513,Z513⟩,⟨Z1414,Z6046,Z1414,Z1414⟩,⟨(R u108 Z2275 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3540⟩,⟨⟨(R Z774 u80 80),(R Z5121 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),Z6494,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7740 u128 128),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3816⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4466,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1145,Z5453,Z1145,Z1145⟩,⟨Z1860,(R (R Z6937 u16 16) u80 80),Z1860,Z1860⟩,(R u39 Z2801 39)⟩,⟨⟨(R Z377 u16 16),Z4804,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1328,Z5679,Z1328,Z1328⟩,⟨(R (R Z2080 u103 103) u120 120),Z7356,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z556,Z4991,Z556,Z556⟩,⟨Z1451,Z6146,Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3616⟩,⟨⟨(R Z933 u84 84),(R Z5158 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1630 u16 16),(R (R Z6749 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2510 113),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z5174 u14 14) u56 56) u120 120),Z980,Z980⟩,⟨(R Z1654 u128 128),Z6756,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4500 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z5475,Z1155,Z1155⟩,⟨Z1867,(R (R Z6944 u16 16) u80 80),Z1867,Z1867⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z383,Z4814,Z383,Z383⟩,⟨Z1335,(R (R Z5704 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z561,Z5003,Z561,Z561⟩,⟨(R u29 Z1468 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z7500 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4107 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),Z5238,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1730,(R (R Z6788 u16 16) u80 80),Z1730,Z1730⟩,(R u113 Z2553 113)⟩,⟨⟨Z286,Z4594,Z286,Z286⟩,⟨Z1192,Z5531,Z1192,Z1192⟩,⟨Z1951,Z7091,Z1951,Z1951⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u65 Z440 65),(R (R Z4855 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5798 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u108 Z2166 108),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3326⟩,⟨⟨(R u108 Z600 108),(R Z5064 u14 14),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1493 93),(R (R Z6331 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z7622 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4176 u14 14) u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5278,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z6819,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u39 Z310 39),(R (R Z4696 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1213 20),Z5589,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1976,Z7238,Z1976,Z1976⟩,Z3016⟩,⟨⟨Z501,(R Z4911 u14 14),Z501,Z501⟩,⟨Z1400,Z5978,Z1400,Z1400⟩,⟨(R u108 Z2220 108),(R (R Z7442 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3462⟩,⟨⟨(R Z721 u80 80),(R Z5104 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6406,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7691,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4354 u56 56) u120 120),Z141,Z141⟩,⟨Z1132,Z5430,Z1132,Z1132⟩,⟨(R u108 Z1849 108),Z6850,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2734⟩,⟨⟨Z353,(R Z4757 u14 14),Z353,Z353⟩,⟨(R u93 Z1286 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2037 39),(R (R Z7301 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3051⟩,⟨⟨Z525,Z4965,Z525,Z525⟩,⟨(R u20 Z1421 20),Z6066,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z7464 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3568⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5131 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6534,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u108 Z2472 108),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5189 u14 14) u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6769,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2519 113)⟩,⟨⟨Z244,Z4535,Z244,Z244⟩,⟨Z1170,(R (R Z5490 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z1920 u103 103),(R Z6991 u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z391,(R (R Z4822 u56 56) u120 120),Z391,Z391⟩,⟨Z1347,(R (R Z5721 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2133,(R (R Z7403 u16 16) u80 80),Z2133,Z2133⟩,Z3232⟩,⟨⟨Z567,Z5022,Z567,Z567⟩,⟨(R u29 Z1474 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z7516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4132 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),Z5248,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1759,Z6793,Z1759,Z1759⟩,(R u113 Z2557 113)⟩,⟨⟨Z290,(R (R Z4606 u56 56) u120 120),Z290,Z290⟩,⟨Z1197,(R (R Z5538 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1960,(R Z7151 u128 128),Z1960,Z1960⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z455,Z4875,Z455,Z455⟩,⟨Z1382,(R (R Z5813 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u108 Z2177 108),(R (R Z7426 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3352⟩,⟨⟨(R u108 Z611 108),(R Z5072 u14 14),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1501 29),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7635,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4216,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,(R (R Z5294 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1822,(R Z6828 u128 128),Z1822,Z1822⟩,(R u113 Z2617 113)⟩,⟨⟨(R u39 Z320 39),(R (R Z4720 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1230,Z5601,Z1230,Z1230⟩,⟨(R u39 Z1989 39),Z7249,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z506,(R (R (R Z4917 u14 14) u56 56) u120 120),Z506,Z506⟩,⟨Z1407,Z5994,Z1407,Z1407⟩,⟨Z2231,(R (R Z7447 u16 16) u80 80),Z2231,Z2231⟩,Z3467⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5111 u14 14) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z6434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z7699,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3767⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4408 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1137,Z5436,Z1137,Z1137⟩,⟨(R u108 Z1853 108),(R Z6873 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z2769 126)⟩,⟨⟨Z360,Z4770,Z360,Z360⟩,⟨Z1304,Z5657,Z1304,Z1304⟩,⟨Z2045,Z7321,Z2045,Z2045⟩,(R u124 Z3087 124)⟩,⟨⟨Z544,Z4970,Z544,Z544⟩,⟨(R u20 Z1430 20),Z6086,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z7475 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3575⟩,⟨⟨Z908,(R Z5139 u14 14),Z908,Z908⟩,⟨(R u93 Z1594 93),Z6554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2497 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4035 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z992 20),Z5221,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2528 49)⟩,⟨⟨Z270,(R (R Z4540 u56 56) u120 120),Z270,Z270⟩,⟨Z1177,(R (R Z5505 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1936,(R (R Z7069 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z4834 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1353,Z5742,Z1353,Z1353⟩,⟨Z2156,(R (R Z7409 u16 16) u80 80),Z2156,Z2156⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z586 u16 16),Z5046,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7567,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4151 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1008 20),Z5257,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1763,(R Z6805 u128 128),Z1763,Z1763⟩,(R u49 Z2579 49)⟩,⟨⟨Z295,Z4655,Z295,Z295⟩,⟨Z1201,Z5552,Z1201,Z1201⟩,⟨Z1966,(R (R Z7191 u16 16) u80 80),Z1966,Z1966⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z486,(R (R Z4894 u56 56) u120 120),Z486,Z486⟩,⟨Z1388,(R (R Z5849 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2189,(R (R Z7432 u16 16) u80 80),Z2189,Z2189⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5091 u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z6358,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z7644,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4238 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,(R (R Z5303 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1830,Z6833,Z1830,Z1830⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z340,Z4742,Z340,Z340⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5613 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2000 39),Z7259,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z510,(R (R Z4933 u56 56) u120 120),Z510,Z510⟩,⟨Z1411,Z6034,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3530⟩,⟨⟨(R Z771 u80 80),(R Z5117 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),Z6470,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z7722 u128 128),Z2435,Z2435⟩,Z3810⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4443,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1142,Z5445,Z1142,Z1142⟩,⟨Z1857,(R (R Z6933 u16 16) u80 80),Z1857,Z1857⟩,(R u126 Z2780 126)⟩,⟨⟨Z372,(R (R Z4780 u56 56) u120 120),Z372,Z372⟩,⟨Z1322,(R (R Z5668 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2074,(R Z7352 u128 128),Z2074,Z2074⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨Z1445,Z6114,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3595⟩,⟨⟨(R Z930 u84 84),(R Z5147 u14 14),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z6716 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2507 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4051 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z996 20),(R (R Z5231 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2549 113)⟩,⟨⟨Z281,Z4567,Z281,Z281⟩,⟨Z1183,Z5520,Z1183,Z1183⟩,⟨Z1945,(R (R Z7076 u16 16) u80 80),Z1945,Z1945⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z404 u80 80),(R (R Z4845 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1357,(R (R Z5770 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2160 u44 44),(R (R Z7413 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z593,(R Z5059 u14 14),Z593,Z593⟩,⟨(R u93 Z1487 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z7578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4167 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z6810,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2603 113)⟩,⟨⟨Z299,(R (R Z4680 u56 56) u120 120),Z299,Z299⟩,⟨(R u20 Z1206 20),(R (R Z5573 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1972,(R (R Z7196 u16 16) u80 80),Z1972,Z1972⟩,(R u126 Z2990 126)⟩,⟨⟨Z496,(R Z4907 u14 14),Z496,Z496⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R Z2211 u44 44),(R (R Z7436 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3434⟩,⟨⟨Z715,(R (R (R Z5098 u14 14) u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1532 93),Z6382,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7659 u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4333,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z5420,Z1122,Z1122⟩,⟨(R Z1840 u44 44),Z6842,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z349 u103 103),(R Z4753 u14 14),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5634 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),(R (R Z7296 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3038⟩,⟨⟨Z517,Z4955,Z517,Z517⟩,⟨(R u20 Z1415 20),Z6050,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7457 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3542⟩,⟨⟨Z776,(R (R (R Z5123 u14 14) u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1580 93),Z6498,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2459 u16 16),Z7742,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4479,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1146,(R (R Z5460 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u108 Z1861 108),(R (R Z6938 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2802⟩,⟨⟨(R Z378 u16 16),Z4806,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1329,(R (R Z5689 u56 56) u120 120),Z1329,Z1329⟩,⟨(R (R Z2081 u103 103) u120 120),Z7362,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 Z3201 126)⟩,⟨⟨Z557,Z4992,Z557,Z557⟩,⟨(R u124 Z1452 124),Z6154,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3617⟩,⟨⟨Z934,(R Z5159 u14 14),Z934,Z934⟩,⟨(R Z1631 u16 16),Z6750,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2511 113),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R (R (R Z5179 u14 14) u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6758,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z227 65),Z4511,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,(R (R Z5477 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2835 u120 120)⟩,⟨⟨Z385,Z4815,Z385,Z385⟩,⟨Z1341,(R (R Z5713 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z562,(R (R Z5008 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1469 29),Z6238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z7501,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4108 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1001 20),(R (R Z5243 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1735,(R (R Z6789 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2554 113)⟩,⟨⟨Z287,Z4595,Z287,Z287⟩,⟨Z1193,Z5533,Z1193,Z1193⟩,⟨Z1953,(R Z7094 u128 128),Z1953,Z1953⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u65 Z441 65),(R (R Z4864 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5801,Z1368,Z1368⟩,⟨(R u108 Z2174 108),(R (R Z7423 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3333⟩,⟨⟨(R u108 Z601 108),(R Z5066 u14 14),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1494 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z7629 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4187 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5279,Z1091,Z1091⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,(R u113 Z2614 113)⟩,⟨⟨Z314,Z4707,Z314,Z314⟩,⟨Z1215,(R (R Z5594 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z1983 39),Z7239,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3018⟩,⟨⟨Z502,(R Z4912 u14 14),Z502,Z502⟩,⟨Z1401,Z5982,Z1401,Z1401⟩,⟨(R u108 Z2223 108),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3463⟩,⟨⟨Z722,(R Z5106 u14 14),Z722,Z722⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z7695,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3763⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4356 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1133,Z5431,Z1133,Z1133⟩,⟨Z1850,(R Z6855 u128 128),Z1850,Z1850⟩,Z2753⟩,⟨⟨Z354,(R Z4761 u14 14),Z354,Z354⟩,⟨(R u93 Z1287 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),(R (R Z7303 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z531,Z4966,Z531,Z531⟩,⟨(R u20 Z1424 20),Z6070,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2283 108),(R (R Z7466 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5132 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z6535,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2485 u80 80) u128 128),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z5213,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6770,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2521 113)⟩,⟨⟨Z247,(R (R Z4537 u56 56) u120 120),Z247,Z247⟩,⟨Z1172,Z5493,Z1172,Z1172⟩,⟨Z1924,(R Z7015 u128 128),Z1924,Z1924⟩,Z2893⟩,⟨⟨Z392,Z4825,Z392,Z392⟩,⟨Z1348,(R (R Z5734 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2136,(R (R Z7405 u16 16) u80 80),Z2136,Z2136⟩,Z3234⟩,⟨⟨Z568,(R (R Z5025 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1475 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z7518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1005 20),Z5249,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1760,Z6794,Z1760,Z1760⟩,(R u113 Z2558 113)⟩,⟨⟨Z291,(R (R Z4607 u56 56) u120 120),Z291,Z291⟩,⟨Z1198,Z5541,Z1198,Z1198⟩,⟨Z1961,(R (R Z7173 u16 16) u80 80),Z1961,Z1961⟩,(R u124 Z2976 124)⟩,⟨⟨Z459,(R (R Z4885 u56 56) u120 120),Z459,Z459⟩,⟨Z1383,(R (R Z5839 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u108 Z2178 108),(R (R Z7428 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3373⟩,⟨⟨(R Z612 u80 80),(R Z5088 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z6350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z7637,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4219,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5297,Z1111,Z1111⟩,⟨Z1824,Z6829,Z1824,Z1824⟩,Z2626⟩,⟨⟨Z328,(R Z4733 u14 14),Z328,Z328⟩,⟨Z1235,Z5602,Z1235,Z1235⟩,⟨(R u39 Z1996 39),Z7251,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z507,Z4923,Z507,Z507⟩,⟨Z1408,Z5998,Z1408,Z1408⟩,⟨Z2241,(R (R Z7448 u16 16) u80 80),Z2241,Z2241⟩,Z3495⟩,⟨⟨(R Z747 u16 16),(R Z5114 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z6450,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R Z7704 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3773⟩⟩,⟨⟨⟨Z163,Z4422,Z163,Z163⟩,⟨Z1138,Z5437,Z1138,Z1138⟩,⟨Z1854,(R (R Z6886 u16 16) u80 80),Z1854,Z1854⟩,(R u126 Z2777 126)⟩,⟨⟨Z365,Z4771,Z365,Z365⟩,⟨Z1307,(R (R Z5659 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2048,(R Z7331 u128 128),Z2048,Z2048⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z545,Z4973,Z545,Z545⟩,⟨Z1440,Z6090,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7477 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3578⟩,⟨⟨Z926,(R Z5141 u14 14),Z926,Z926⟩,⟨(R u93 Z1595 93),Z6578,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2502 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4036 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z993 20),Z5224,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2530 49)⟩,⟨⟨Z275,Z4551,Z275,Z275⟩,⟨Z1179,Z5509,Z1179,Z1179⟩,⟨Z1937,(R (R Z7070 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z401 u80 80),Z4837,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1354,(R (R Z5743 u56 56) u120 120),Z1354,Z1354⟩,⟨(R Z2157 u44 44),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5047 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z6311 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z7568,Z2329,Z2329⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4156 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),Z5259,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,(R u49 Z2586 49)⟩,⟨⟨Z296,(R (R Z4659 u56 56) u120 120),Z296,Z296⟩,⟨(R u20 Z1202 20),(R (R Z5555 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1968,(R (R Z7192 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z2987 124)⟩,⟨⟨Z488,(R (R Z4900 u56 56) u120 120),Z488,Z488⟩,⟨Z1389,(R (R Z5853 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2203,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2203,Z2203⟩,Z3399⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5093 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z6362,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7648,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4239 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1118,Z5306,Z1118,Z1118⟩,⟨Z1831,(R Z6838 u128 128),Z1831,Z1831⟩,(R u49 Z2682 49)⟩,⟨⟨Z343,(R (R Z4747 u56 56) u120 120),Z343,Z343⟩,⟨(R (R Z1250 u84 84) u120 120),Z5618,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2001 39),Z7266,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z511,Z4936,Z511,Z511⟩,⟨Z1412,(R (R Z6042 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u108 Z2273 108),(R (R Z7453 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3531⟩,⟨⟨(R Z772 u80 80),(R Z5118 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u44 44),Z7733,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3813⟩⟩,⟨⟨⟨Z189,(R (R Z4454 u56 56) u120 120),Z189,Z189⟩,⟨Z1143,Z5447,Z1143,Z1143⟩,⟨(R u108 Z1858 108),(R (R Z6934 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z374 u16 16),Z4799,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1323,Z5674,Z1323,Z1323⟩,⟨(R (R Z2077 u103 103) u120 120),Z7353,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z554,Z4985,Z554,Z554⟩,⟨(R u124 Z1446 124),Z6118,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3614⟩,⟨⟨(R Z931 u84 84),(R Z5150 u14 14),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1628,Z6720,Z1628,Z1628⟩,(R u113 Z2508 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4055,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z997 20),Z5234,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,(R (R Z6784 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2550 113)⟩,⟨⟨Z282,(R (R Z4575 u56 56) u120 120),Z282,Z282⟩,⟨Z1187,Z5521,Z1187,Z1187⟩,⟨Z1946,(R (R Z7078 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z405 u80 80),Z4848,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1358,(R (R Z5775 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2162 u44 44),(R (R Z7417 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3274⟩,⟨⟨Z594,(R Z5060 u14 14),Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z7580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z6812,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨Z300,Z4691,Z300,Z300⟩,⟨(R u20 Z1207 20),(R (R Z5577 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1973,(R (R Z7198 u16 16) u80 80),Z1973,Z1973⟩,(R u126 Z2991 126)⟩,⟨⟨Z497,(R Z4908 u14 14),Z497,Z497⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R (R Z7438 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3437⟩,⟨⟨(R Z718 u80 80),(R Z5101 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6386,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2394 45),(R Z7677 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1124,Z5422,Z1124,Z1124⟩,⟨Z1845,Z6844,Z1845,Z1845⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z350 u103 103),(R Z4754 u14 14),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,Z5637,Z1254,Z1254⟩,⟨(R u39 Z2032 39),(R (R Z7297 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3043⟩,⟨⟨Z518,Z4957,Z518,Z518⟩,⟨Z1416,Z6054,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5126 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z6502,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z7747 u128 128),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3830⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4487,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1147,Z5464,Z1147,Z1147⟩,⟨(R u108 Z1862 108),(R (R Z6940 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z379 u16 16),(R (R Z4809 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1330,(R (R Z5694 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2082 u120 120),Z7371,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z558,Z4993,Z558,Z558⟩,⟨(R u124 Z1455 124),(R (R Z6174 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2312 45),Z7489,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3618⟩,⟨⟨Z936,(R (R (R Z5161 u14 14) u56 56) u120 120),Z936,Z936⟩,⟨(R Z1632 u16 16),Z6753,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2512 113),(R Z3979 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27422 ok27422)
