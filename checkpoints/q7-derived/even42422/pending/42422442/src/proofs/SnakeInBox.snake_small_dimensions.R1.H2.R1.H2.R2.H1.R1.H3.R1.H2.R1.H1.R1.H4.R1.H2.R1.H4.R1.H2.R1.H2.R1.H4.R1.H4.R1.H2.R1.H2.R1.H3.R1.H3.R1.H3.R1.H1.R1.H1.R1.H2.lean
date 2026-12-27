import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 96767089967126) (lf 57349)) (node (lf 100617059377319) (lf 117653516083264) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 8264952088618760306734) (lf 17114325175) (lf 17114325175)) (node (lf 6510321745) (lf 1130531060959739942) (lf 6510321745) (lf 6510321745))) (node (node (lf 13356032135) (lf 3457327) (lf 107763951239216) (lf 13356032135)) (node (lf 130303739125901) (lf 17047249022) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 9298276004821570879540) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 16846323828) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219407) (lf 3408225) (lf 5436219407) (lf 5436219407)) (node (lf 8929043885775664726162) (lf 810740302507048990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 123158724870216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654017630382) (lf 9003083039456151584776) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 237595) (lf 1134993975838007326) (lf 237595) (lf 237595)) (node (lf 136901614297257) (lf 100066833055798) (lf 136901614297257) (lf 136901614297257)) (node (lf 778333) (lf 792710508485935116) (lf 778333) (lf 778333)) (node (lf 9150697582724241866934) (lf 96766553096206) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597575) (lf 3211529) (lf 8781587010278994346006) (lf 1597575)) (node (lf 97318121824393) (lf 13423370312) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 1116988373153087534) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1071953478740197424) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3473723) (lf 108863999754296) (lf 13624254603)) (node (lf 26941189349415) (lf 6715389547731715719196) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 12214452278) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 6493893499862860808200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8264952079822667284510) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097868) (lf 14227767374) (lf 15034097868) (lf 15034097868)) (node (lf 64328208916533) (lf 7674638245168773726220) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14832345229) (lf 94563235029036) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 14228455508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 792718756098211854) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 8781541969884674048014) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 108862657576996) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 1597518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 8265105211006091182126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 13154607172) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3162439) (lf 8707800059272789360708) (lf 112710479093893)) (node (lf 97318524477583) (lf 819740899323330588) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 954875276826345536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295474325) (lf 3244417) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 1008893184392560670) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 123159664394326) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618513108) (lf 6493920524759159963662) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1843357) (lf 98960543318068) (lf 1843357) (lf 1843357)) (node (lf 9224227824150015983770) (lf 7527082324569524437036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 792718756500865044) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 90169885884436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 108862791794726) (lf 4764803079)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 963880284776317062) (lf 12080119860) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 1071965573368102982) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301854223) (lf 3375445) (lf 127557308317776) (lf 5301854223)) (node (lf 35737416622125) (lf 112160655638556) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 1008923970718318656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 9002893888271801679880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282224791) (lf 1144000075715338268) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 9150539910550412492830) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 1130494775062216712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204444672231) (lf 6789140487533087719438) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 95119098552453) (lf 12215148598) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 918828887218683948) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1130534358420930582) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443547838) (lf 134150351650836) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 101165136543766) (lf 286727)) (node (lf 127004935774343) (lf 1335360) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592313) (lf 8264961095818015064110) (lf 4362592313) (lf 4362592313)) (node (lf 123709958095056) (lf 1130538757541249062) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 4899020805) (lf 3391797) (lf 8707800048277673082928) (lf 4899020805)) (node (lf 130304812916909) (lf 1144052852273938499) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 12214337590) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219401) (lf 3539297) (lf 5436219401) (lf 5436219401)) (node (lf 29140480991253) (lf 774706001621647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 13690847308) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 78074720927756) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 100066833752118) (lf 1302683) (lf 1302683)) (node (lf 16711622837) (lf 1144014372185554998) (lf 16711622837) (lf 16711622837)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 8121147509) (lf 7305739393590442262542) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1335443) (lf 3195149) (lf 134150485868566) (lf 1335443)) (node (lf 128104447402121) (lf 1008918473160097859) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3408193) (lf 8707800052675719594040) (lf 1155085)) (node (lf 25841409253391) (lf 94568469331996) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 123157516910646) (lf 15772246155) (lf 15772246155)) (node (lf 1117020816129425576) (lf 78074452492296) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 819741997895434270) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1117015860944044110) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 101164465455116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 11543273516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 1144037461929738336) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 136905708437688) (lf 8707800029585975410702) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 129753378816036) (lf 13221568645)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 9298167915131978907694) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517))) (node (node (lf 918820095354028164) (lf 3342663) (lf 130855037943876) (lf 918820095354028164)) (node (lf 96218744414351) (lf 918820090991345692) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1117004865827602496) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 9002758780282980319240) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230220957683957892) (lf 819744752848519196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 1144001175226941470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 136354475212896) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 81373390077966) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 7527091331768779194412) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 16845537300) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 7305703368091958116372) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 127554489745446) (lf 2617434119)) (node (lf 59926672416805) (lf 1135030259721961539) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 112162266251316) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 13959913552) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3359063) (lf 135253889826896) (lf 96217938911367)) (node (lf 1369129474381430828) (lf 1116978477548552220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898083468) (lf 1117015860944044096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930401964) (lf 114358336749576) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429905047) (lf 89620801388574) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136309) (lf 136350046027806) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 10402988040) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 9076536752677232869390) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 1116999922186387510) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 9371864818334892130348) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 891802896575283236) (lf 8523604055) (lf 8523604055)) (node (lf 8523849849) (lf 90170020102166) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7674737329858134196246) (lf 1106053)) (node (lf 8486285992611741450374) (lf 136347495456832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 9371765740242601426990) (lf 565315) (lf 565315)) (node (lf 876647) (lf 882802294390292528) (lf 876647) (lf 876647))) (node (node (lf 11342520453) (lf 3408183) (lf 127555160834096) (lf 11342520453)) (node (lf 130303739076749) (lf 711654508266242076) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 109963377180726) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760200) (lf 1130538762775740532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1225023082331226120) (lf 3178857) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 64324987297813) (lf 7379481342685233922078) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 6051207673089068548108) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 123156577935456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 1376320) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1130534357749841932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147449) (lf 7305793436785970806798) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 872488965) (lf 3457297) (lf 91270471270436) (lf 872488965)) (node (lf 101716168319113) (lf 1117004865827602499) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 112161863598126) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 16845832248) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 3522881) (lf 127555697705016) (lf 5167620109)) (node (lf 91276186993368266130636814) (lf 783712101364776988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020815994978472) (lf 6051207670890045292552) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1135043453861691470) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028021) (lf 108861046964236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572064459407374) (lf 95662008434734) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 1135043456814514296) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 936833944174329870) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 129751902421006) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 7674638259462424887334) (lf 11074183301)) (node (lf 3154468875) (lf 1135023662652096579) (lf 3154468875) (lf 3154468875)) (node (lf 47834057990151) (lf 139649654702126) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 936857584546742342) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707908) (lf 3539277) (lf 8707800060372300988486) (lf 918828892453707908)) (node (lf 131404458745999) (lf 1008892084880932892) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 123151745400896) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 8560081958509419560968) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 30238650327047) (lf 918820090991370268) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 9371864810638310735902) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 9372081019704308629600) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511223) (lf 6789077437138304417806) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 100060054945846) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 94563235004460) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130504671606538262) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 135251071254566) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 16644333688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 1116991671688085556) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1130537660848177232) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988618) (lf 3539287) (lf 134155988795496) (lf 95668115988618)) (node (lf 11879678120) (lf 123155772080156) (lf 11879678120) (lf 11879678120)) (node (lf 61028197556295) (lf 17046683712) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 127552476479496) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659209) (lf 954852741804097566) (lf 10134659209) (lf 10134659209)) (node (lf 11511308769138242404404) (lf 918828893258481708) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122609976533143) (lf 1130533257969762312) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 7305658328797149446158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 109964249595968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 1130500274633703462) (lf 8523603999) (lf 8523603999)) (node (lf 8523817025) (lf 7305658333195195957270) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8781541974282720559126) (lf 1597573)) (node (lf 101716168335525) (lf 139646432993344) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 954858784151830574) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 936845489918836784) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3277113) (lf 135251742343216) (lf 1138699)) (node (lf 8707709976289488486540) (lf 774711505353801756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 8265060179407863906358) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 76974940848136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 9150368773764572102686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396644407632502292552) (lf 136353133035596) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727597867093) (lf 9002749775282748817420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 139649252352126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 13423149128) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1130485979371716622) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 7674737325460087685134) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8781442902787499622436) (lf 1409392645)) (node (lf 128104984289417) (lf 117658683621454) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 1135002771931119662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3227973) (lf 135252279214136) (lf 95118293049483)) (node (lf 91277957943850287122137102) (lf 8264952078723155656732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 13422362688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 82472499068936) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 918821190502973470) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 136353669906516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 129751768203276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 11678277678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 8264925065921484406828) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1071941932995690510) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 6124994653782087483412) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3490079) (lf 7305739406784581795878) (lf 1105927)) (node (lf 11745452171) (lf 14362632278) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 100067638165556) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 13288562758) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723147) (lf 3457359) (lf 129755660517446) (lf 5301723147)) (node (lf 8781505959783715651726) (lf 1144000075715313692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1008922871206674496) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 9076626821371245559816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 10469531676) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1116979577060179998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 85221681618958) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971785714155574) (lf 82472901722126) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10773348923200854310916) (lf 100060793167926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058221) (lf 11543248940) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1130517865746268182) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388959) (lf 9002947938064399990804) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 8781478938181588418608) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 16912449603) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 9150593965840568942644) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 15838961772) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457229) (lf 3473755) (lf 135255768875116) (lf 3288457229)) (node (lf 12148170899) (lf 138548935098396) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 1135017065582280776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663206) (lf 135249057988616) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1515669) (lf 1008913529518686238) (lf 1515669) (lf 1515669)) (node (lf 101717107974313) (lf 98967321313332) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 698139315498287116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 6789194530728616263694) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10847144912193109418018) (lf 5235040320) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341871) (lf 136350985551916) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 6789194535126662774806) (lf 8389402689) (lf 8389402689)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 9076590800270807924758) (lf 155653)) (node (lf 127005338443943) (lf 123156241842240) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1130533259983028262) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7305658333200028598407) (lf 3506479) (lf 7674737344151785357360) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 9372062981116543303732) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 16846340214) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288440841) (lf 3473761) (lf 3288440841) (lf 3288440841)) (node (lf 1482805) (lf 819747501761806366) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 136352864600136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983726) (lf 6493893502061884063756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253979) (lf 94569275613228) (lf 253979) (lf 253979)) (node (lf 16711622839) (lf 1008906383364194358) (lf 16711622839) (lf 16711622839)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 9372063017957162926262) (lf 8560081961807954444302) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1204363) (lf 3227913) (lf 127553416003606) (lf 1204363)) (node (lf 128104984289447) (lf 1144024269602144328) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 1135002771931004974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1130537658700693552) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3506491) (lf 8781541992974418231352) (lf 11476787339)) (node (lf 26941189316623) (lf 774704902110019612) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 1116992771199713334) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 6789041405042750504968) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161436819) (lf 3162487) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097864) (lf 1008923970718318670) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028083) (lf 96766418878476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914386137229) (lf 954857689941966892) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 14362673238) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 792711607997562894) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 9002902898769591320590) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 9002902910864219226148) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 138546787237955) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 117659421818926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 13154345028) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3211591) (lf 9002947964452679057476) (lf 112711552835717)) (node (lf 131403519221927) (lf 8264961085922410414108) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 963882476215304256) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 7305658325498614562824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925125) (lf 734173611149213724) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 10603724830) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 136353804124246) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513076) (lf 6789068429939049660430) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033680028) (lf 98966985883700) (lf 15033680028) (lf 15033680028)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 792714906532446228) (lf 6241755165) (lf 6241755165)) (node (lf 8389566573) (lf 7305658332095684329492) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 8781541983078813581350) (lf 1543626759)) (node (lf 26941055131685) (lf 15033172035) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035937878814244998) (lf 1135006070465888308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3391829) (lf 129756331606096) (lf 5301985295)) (node (lf 3288719405) (lf 9150503880653881835548) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 14362001472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598604) (lf 7674737322161552801800) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429708439) (lf 92369916772382) (lf 14429708439) (lf 14429708439)) (node (lf 9076653868811560468630) (lf 9298113863140357341214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130500272620437512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204444672215) (lf 7305649321597894688782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125905692598437) (lf 12214362166) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091037) (lf 8265060173910305767468) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 6493992586751244533782) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 7305793441184017317910) (lf 548871)) (node (lf 100617059360903) (lf 548928) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575929) (lf 100067235512366) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 828759092217905179) (lf 843877) (lf 843877))) (node (node (lf 1188989884648439812) (lf 3424565) (lf 8781587024572645507120) (lf 1188989884648439812)) (node (lf 130304007577741) (lf 6346391615862070296604) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1116992771199598646) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1130534364192292972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005487863463944) (lf 3195235) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 31339638464533) (lf 7379472335485979164702) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 8265096220299510841420) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 6493920523659648335884) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 11275624512) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 112161460944960) (lf 16711622825) (lf 16711622825)) (node (lf 778315) (lf 10403020812) (lf 778315) (lf 778315)) (node (lf 66528440393833) (lf 7674674275065304383502) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597587) (lf 3244301) (lf 135249997512726) (lf 1597587)) (node (lf 101716705222821) (lf 13691543628) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 936849882931986459) (lf 1990891) (lf 1990891))) (node (node (lf 1946263563) (lf 3440961) (lf 8781587028970692018232) (lf 1946263563)) (node (lf 61026049810471) (lf 9150359765465805717532) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 9150593966940080570422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 9076437670186895654920) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 819741998834958366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 16643981390) (lf 7718232147) (lf 7718232147)) (node (lf 139104664576181) (lf 9076626823570268815372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 13087637548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 16644374648) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130511268139532302) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933496) (lf 8781587005880947834894) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 135250937036836) (lf 10000375941)) (node (lf 3154485291) (lf 14228414548) (lf 3154485291) (lf 3154485291)) (node (lf 56630687899719) (lf 9371954891426951331886) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 3375437) (lf 134153572876356) (lf 918828891447050372)) (node (lf 131403384971431) (lf 85767141982236) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 1135019264605519936) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590572) (lf 6789194527430081380360) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 89620667170844) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7822320294045380313118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319253) (lf 138553498501216) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040562678857908) (lf 6051207674188580175886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 819749695416352812) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1130538756333289492) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 96766955749396) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 129753513033766) (lf 4764917767)) (node (lf 59926672416781) (lf 1135030264486920288) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 9150503893848021368884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 13959651408) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3408215) (lf 9003074071839315427408) (lf 783713206178758790)) (node (lf 97318524526761) (lf 8265096193911231774748) (lf 97318524526761) (lf 97318524526761)) (node (lf 61028331806791) (lf 1144037459110920256) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 8707800026287440527368) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 86865915412510) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023607) (lf 138549069316126) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 9127813128) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 6494001589552452780046) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 1135007169977540662) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 11543363628) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 11007123492) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 8781388851895389683734) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 108861718052886) (lf 1138821)) (node (lf 8486322021408760414342) (lf 138549404860480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 900815587818078254) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1130511270421233712) (lf 843843) (lf 843843))) (node (node (lf 13490004101) (lf 3424567) (lf 129754184122416) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 86871887822876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 9298059833138968330294) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282196222757368004680) (lf 5239505895649074839560) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1225023082331209736) (lf 3211625) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93089501971846011145191444) (lf 7822203200455068467230) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 117661435084876) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 82472767504396) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164980977407000588) (lf 1376419) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 136350717116480) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 7674728318260832927758) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 6789194542823244169252) (lf 1409359877)) (node (lf 128105521160357) (lf 1135019264605519939) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 1008901980485697582) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3547567) (lf 129754720993336) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 8264925057125391384604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 9298276005921082507318) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 9297978755151535980574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1144052852273938510) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205973) (lf 114358605185036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546511) (lf 107214061174830) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 1144050656069271672) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 10403037198) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 130851414065166) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 96768163708966) (lf 13221666949)) (node (lf 11745468587) (lf 1144030864524427348) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 819754092523339828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 1130517868967493702) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3359055) (lf 8781587036667273412678) (lf 1171471)) (node (lf 7010555477762724118670) (lf 10469507100) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 639040) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944442740780) (lf 7674674271766769500168) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 47830836371463) (lf 89620667285532) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 954849988058923038) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 138555109113976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440148023) (lf 7231799294908138962958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 954857684640202796) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130511268676403222) (lf 14832803997) (lf 14832803997)) (node (lf 8523800687) (lf 107762072190996) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 7305739412282139934768) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 16643981379) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 116560312827956) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1130538760359821392) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988614) (lf 3359067) (lf 135255500439656) (lf 95668115988614)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 1135043453861691456) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538450182190) (lf 129751499767816) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237129) (lf 954849988058832926) (lf 1237129) (lf 1237129)) (node (lf 1405189058262908980) (lf 11544100908) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 7674593210272011567118) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368103) (lf 112161125400640) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 117659287601196) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 7674593214670058078230) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9076689879462610255894) (lf 1138823)) (node (lf 92919941079177) (lf 963880284506996808) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 963865983540789294) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 11812429872) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3309881) (lf 7674728341350577111096) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 92369446240284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 112162400469046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915945) (lf 5460875831733246869512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9297942726354516951070) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 138552156323916) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867061) (lf 7674593209172499939340) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312397) (lf 819749701120606252) (lf 10537312397) (lf 10537312397)) (node (lf 516123) (lf 13691584588) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 8121032761) (lf 108861181181966) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 9002803831672416895012) (lf 2483134469)) (node (lf 128105521160329) (lf 123151745400899) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 1144009971320078382) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3260741) (lf 108864805060676) (lf 112710479093899)) (node (lf 97318524510375) (lf 98966515908636) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 1135017065582231616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 8707538817509052563464) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 31339772698647) (lf 86866653610014) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 138552693194836) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 134149814779916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302685) (lf 13087653934) (lf 1302685) (lf 1302685)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1130534357884059662) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 6493929535256949604372) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 101166210285606) (lf 1006706695)) (node (lf 15772016811) (lf 14362001475) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 918833285130879028) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 16845946950) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 3539279) (lf 130855172161606) (lf 2080497671)) (node (lf 8781505959783715618958) (lf 109961632350236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 14227767360) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 7674728314962298044424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 13087506460) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1134993975838097438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 96767426125872) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672243) (lf 8559964868217642598414) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10773348927598900822020) (lf 954863187500105782) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058205) (lf 1116987273641459756) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 10403102742) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310388927) (lf 127553281785876) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 9002839867066505691184) (lf 13355835527)) (node (lf 97318390292645) (lf 16913031292) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 136351522422836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 16846258284) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940877) (lf 3539291) (lf 135256305746036) (lf 5435940877)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 1144024264971239496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 8707908112678497615880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1515657) (lf 10940039198) (lf 1515657) (lf 1515657)) (node (lf 12416639157) (lf 12080971828) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1130484879725854732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968363734) (lf 7231916388498450808846) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10847144907794593103878) (lf 116559171977280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341855) (lf 138550008840236) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 936839992360697894) (lf 14967038111) (lf 14967038111)) (node (lf 8120967233) (lf 7231916392896497319958) (lf 8120967233) (lf 8120967233)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 7305739397988488773654) (lf 90119)) (node (lf 100616656707719) (lf 123158389325888) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 7379517380278345973806) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 1071947981182058534) (lf 15101321425) (lf 15101321425))) (node (node (lf 1122313) (lf 3522863) (lf 108863462883376) (lf 1122313)) (node (lf 130304007577765) (lf 1135043453861691459) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 100060793143350) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1130533264412213352) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435924489) (lf 3490145) (lf 5435924489) (lf 5435924489)) (node (lf 31339638579237) (lf 92369580458014) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 6789041407241773760524) (lf 7986913395) (lf 7986913395))) (node (node (lf 221203) (lf 95668787241006) (lf 221203) (lf 221203)) (node (lf 12416622761) (lf 12215189558) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 1130511268005314572) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 9076590795872761413646) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335435) (lf 3293449) (lf 129752439291926) (lf 1335435)) (node (lf 101716168335497) (lf 112161125417036) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 1144009971319963694) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1130538758212337712) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3350935) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 61026184060967) (lf 774704903049543708) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 7305550239107557474312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9150395795362336374814) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 14362001486) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 8560081960708442816524) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8117414155484147122316) (lf 1008900880973979692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 15033761888) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 828747553117241358) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 9076689875064563744782) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 114360215797796) (lf 9463472261)) (node (lf 8560118009301034123400) (lf 139648916504654) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172895966150788) (lf 123156980039726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 16845930564) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552966797) (lf 3260743) (lf 127556503011396) (lf 112711552966797)) (node (lf 105015240155279) (lf 100066027552796) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323595) (lf 1008918473160097856) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 7674593206973476683784) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 92369916755996) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 1116979577060065310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 138552827412566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618382004) (lf 7305577264003856629774) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 9150395803058917769260) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 882790749048438804) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 91269397528596) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 114360350015526) (lf 2617368583)) (node (lf 24741897609229) (lf 15033983072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3424597) (lf 130855843250256) (lf 43433863667727)) (node (lf 4362477615) (lf 9371864809538799108124) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 1135024762163740736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598572) (lf 108860778528776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12282159239) (lf 783715955963707422) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1130511267736879112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672183) (lf 90169483231246) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 13087719478) (lf 125906229469349) (lf 125906229469349)) (node (lf 1135011022027194524) (lf 112161729380396) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510338079) (lf 792723704772952100) (lf 6510338079) (lf 6510338079)) (node (lf 1148553160883421374) (lf 7305649325995941199894) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 107762206408726) (lf 286739)) (node (lf 127005875364007) (lf 1597504) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 9150404811357684154414) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 828759096714264624) (lf 876645) (lf 876645))) (node (node (lf 11342520455) (lf 3522869) (lf 9002947953457562779696) (lf 11342520455)) (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 1135007169977516086) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080049508360) (lf 3309923) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 116561923440716) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 6789068428839538032652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 11275624526) (lf 1269899) (lf 1269899)) (node (lf 1116994424628740264) (lf 11274928192) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 680011) (lf 16845471756) (lf 680011) (lf 680011)) (node (lf 66528440393785) (lf 101164599672846) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 13690830915) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 936849885817864248) (lf 1925315) (lf 1925315))) (node (node (lf 5167489035) (lf 3473729) (lf 9002947957855609290808) (lf 5167489035)) (node (lf 61027123585063) (lf 9297933718055750565916) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 136351656640566) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 6493920521460625080328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 7896026205547059920926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 16912449614) (lf 5839151123) (lf 5839151123)) (node (lf 139104933028069) (lf 107761535320076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399830) (lf 1135001672419401772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 16912810108) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 891797947900542990) (lf 1663131) (lf 1663131)) (node (lf 136905708339384) (lf 9076734911060837531662) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 6789194543922755797030) (lf 11074117765)) (node (lf 3020251147) (lf 14227767363) (lf 3020251147) (lf 3020251147)) (node (lf 47833655336967) (lf 136351119769646) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906709733) (lf 1130537660042870852) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707914) (lf 3391821) (lf 135253084520516) (lf 918828892453707914)) (node (lf 131403384971407) (lf 954848888547180572) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 1144026463994478656) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 7674638242969750470664) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650327059) (lf 85766403784732) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 109961766567966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 139653010145376) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1116991671687995444) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 1139548160517701820) (lf 9002803822876323872788) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 130853024677926) (lf 4765048839)) (node (lf 59927477723173) (lf 1144037461594194016) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 1008905279020580916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 16846028880) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 3424599) (lf 129757942218856) (lf 86871016292486)) (node (lf 11879694508) (lf 116558702215196) (lf 11879694508) (lf 11879694508)) (node (lf 44535523106831) (lf 16643981376) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413527748780) (lf 8781587002582412951560) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7896026205551422750854) (lf 918821190502998046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 139648580960286) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 16845438984) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 6789149494732342476814) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 1135001672419491884) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 16845668388) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 6494001593950499291158) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8560181045397803286550) (lf 1204357)) (node (lf 8486322024707295297670) (lf 138546787147840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 918829986595995694) (lf 614467) (lf 614467)) (node (lf 843811) (lf 891809493645049904) (lf 843811) (lf 843811))) (node (node (lf 13490266249) (lf 3178809) (lf 130853695766576) (lf 13490266249)) (node (lf 8707709976289488486564) (lf 9150296715071022415900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 9371846809433940754486) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598311496) (lf 6493884492663606050824) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 8264925058224903012382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 123158993305676) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 9002686724887965515788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 1376323) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007677) (lf 138549740404800) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 1130538755796418572) (lf 1810643) (lf 1810643)) (node (lf 8121131113) (lf 107761669537806) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2483101701) (lf 3358995) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 128104447385737) (lf 1144026466477916236) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 11677581358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 1130534360702631992) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3178821) (lf 130854232637496) (lf 42334217805837)) (node (lf 91277957880799342247591950) (lf 95667980976156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162573) (lf 9372062982216054931510) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 7305586267904576503816) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 3539325) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 9371765731446508404766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 117661971955796) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 8560226075896518934540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12819095695) (lf 95662746656814) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 1144052855092527228) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 16845488142) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 134149948997646) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 8707655927592038826022) (lf 13221798021)) (node (lf 11611234443) (lf 1008923977362178134) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 819754093462863924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 13288128539) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497675) (lf 3408207) (lf 9002947965552190685254) (lf 2080497675)) (node (lf 8781505959783715651750) (lf 1116978477548437532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 136347495546944) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 101164197019656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 85767142006812) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 1008893184392675358) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 139654620758136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 7305586271203111387150) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078338053) (lf 918834390481076278) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 963864884029161516) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 891797948437413910) (lf 16980353229) (lf 16980353229)) (node (lf 8523735103) (lf 108861583835156) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 7674674293757002055728) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 16644595832) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 15570526312) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3391835) (lf 130857722298476) (lf 783713206178758790)) (node (lf 3691421747) (lf 9371954881531346681884) (lf 3691421747) (lf 3691421747)) (node (lf 61029271330887) (lf 1144052852273938496) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773485231) (lf 130851011411976) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1515671) (lf 963859941058854942) (lf 1515671) (lf 1515671)) (node (lf 1405189058732695606) (lf 11678318638) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1108007568553951430) (lf 1130538755527983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323383) (lf 91268994875406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628540203047) (lf 112155286855744) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 8389599329) (lf 91269531746326) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 114359276273686) (lf 1204359)) (node (lf 128104447402149) (lf 13422362659) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 1008901980485582894) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 16845766704) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3359035) (lf 107764488110136) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 918826693429919772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 954863182198456374) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608430249) (lf 5534662808028219293704) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 9371729702649489375262) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 139651667968076) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832345237) (lf 94568939257900) (lf 14832345237) (lf 14832345237)) (node (lf 1007679) (lf 1376334) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 8560181040999756775438) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 101166076067876) (lf 4630618117)) (node (lf 6789194545579406164104) (lf 1335374) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 8265096203806836424750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3293509) (lf 9002902928456405270596) (lf 112711552835723)) (node (lf 131403519221931) (lf 9150395794262824747036) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827885064449117683724) (lf 1144024264971190336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 90169080578056) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312389) (lf 3506559) (lf 10537312389) (lf 10537312389)) (node (lf 65424767508519) (lf 954849988058808350) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 139652204838996) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 135249326424076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15100797085) (lf 1116988373153112110) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 9371729710346070769708) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1130537656418992142) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 82473304375316) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 107763280150566) (lf 1543577607)) (node (lf 15771984011) (lf 1135024762163740739) (lf 15771984011) (lf 15771984011)) (node (lf 127008023044231) (lf 963869282075672628) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 1130531063107223622) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3244369) (lf 134153707094086) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 9298059818845317169180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 1135023662652096576) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 107761266884616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 1116978477548462108) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1144001175227056158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 8781325797102559870990) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 1144008871808335916) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 129752305074196) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 9076626843361478115376) (lf 11208417415)) (node (lf 97318390292621) (lf 17046986878) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 138550545711156) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 16846274670) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457225) (lf 3318163) (lf 3288457225) (lf 3288457225)) (node (lf 12282388627) (lf 9372062967922403770396) (lf 12282388627) (lf 12282388627)) (node (lf 100949364581849158054887438) (lf 116561655005256) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 8781713103371979554824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101165137297544) (lf 10603749406) (lf 101165137297544) (lf 101165137297544)) (node (lf 136901614297269) (lf 1116991674909655092) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553853078) (lf 1130485979237498892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363702) (lf 7305703364793423233038) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10847144912192639614982) (lf 116553870237760) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 139649520484396) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 11141341222) (lf 17114587295) (lf 17114587295)) (node (lf 1729451534465105984) (lf 7305703369191469744150) (lf 1729451534465105984) (lf 1729451534465105984)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 7674674279463350894614) (lf 155655)) (node (lf 127005875314855) (lf 524323) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325151) (lf 7896026214343152943150) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1130537658029604902) (lf 15101305041) (lf 15101305041))) (node (node (lf 4899020807) (lf 3244337) (lf 114361021104176) (lf 4899020807)) (node (lf 103915728511117) (lf 1144052854756982908) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 1008906378532094006) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219405) (lf 3514795) (lf 5436219405) (lf 5436219405)) (node (lf 31339638579221) (lf 11275583518) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 139651399532616) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395719213236274) (lf 7674485122781442850828) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286299) (lf 98967322124340) (lf 1286299) (lf 1286299)) (node (lf 136901614280873) (lf 1116992774421282870) (lf 136901614280873) (lf 136901614280873)) (node (lf 1007709) (lf 891797947766325260) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 7231952417295469838350) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3326217) (lf 130851950936086) (lf 1597579)) (node (lf 128105521160359) (lf 112155421147203) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926090784102505085681668) (lf 7822320302841473335342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 114361557975096) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 117659958689846) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 7674485120582419595272) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1220629) (lf 3342711) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 9297969747952281223198) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 15033172046) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 9002803818478277361676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 1117015864165466208) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130504671069667342) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 127554355527716) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 1008922871206674499) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 9150593962542034059310) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 3293511) (lf 129755526299716) (lf 774704907278172292)) (node (lf 131403519221903) (lf 900805692213428252) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 13690830912) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 91268592222216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670933) (lf 774708756574732316) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 1134993975837982750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 139652339056726) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 7674512145478718750734) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 1008905279020490804) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 9297969755648862617644) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1130512368053829652) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 6789194534027151147028) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 8781587019075087368230) (lf 4764852231)) (node (lf 59926403964965) (lf 1135030262339436640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 8265060178308352278580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 3539285) (lf 134154378182736) (lf 96217938911371)) (node (lf 4362477613) (lf 10469621788) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 15033172032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 9002902895471056437256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14429642887) (lf 819744752982736926) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558581) (lf 123155906297886) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 1130512367248523272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775440087) (lf 8560027918612425900046) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905424130181) (lf 1116992771199623222) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 882795697320525860) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 7674584207470803320854) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8781532967083465801750) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 136350381572160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806208975238779568176) (lf 9297978763947629002798) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 1130504673351368752) (lf 827427) (lf 827427))) (node (node (lf 13490004103) (lf 3359031) (lf 9076734929752535203888) (lf 13490004103)) (node (lf 130304812884133) (lf 711654507326717980) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 1144014369366474806) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598311524) (lf 1130538762373087342) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1225023082331226124) (lf 3342691) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 64325255864341) (lf 783713200876404766) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 9150539935839179931724) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 81373255860236) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 116559508168788) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 123156577386560) (lf 516157) (lf 516157)) (node (lf 1007699) (lf 1130531059214909452) (lf 1007699) (lf 1007699)) (node (lf 8121147497) (lf 9076626824669780443150) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7305658340891777351716) (lf 1089541)) (node (lf 128104984289445) (lf 13691805772) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 8265060175009817395246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283))) (node (node (lf 3020136461) (lf 3506497) (lf 9076734934150581715000) (lf 3020136461)) (node (lf 61026049777679) (lf 9371720694350722990108) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 138550679928886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129196200) (lf 7674512142180183867400) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 8264961087021922041886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 17046683726) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028053) (lf 7674737324360576057356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399822) (lf 95668450885678) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 17047027838) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130512367651176462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905574121656) (lf 127552879132686) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 7181017131) (lf 1117009263874179139) (lf 7181017131) (lf 7181017131)) (node (lf 56630687948871) (lf 138550143057966) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 114362497499206) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 963856087936139292) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 117653516173376) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 96766150443016) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 47830836371475) (lf 107212853215260) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 9372063005305799114848) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 6493929531958414721038) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 100066497396790) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 918828887084367916) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 7674674278363839266836) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 134151559610406) (lf 9597689991)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 12080234548) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1071971070926241872) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3473751) (lf 130857453863016) (lf 95667109314694)) (node (lf 11879694504) (lf 117658213859356) (lf 11879694504) (lf 11879694504)) (node (lf 61028331806735) (lf 16912449600) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 1237141) (lf 89620801503262) (lf 1237141) (lf 1237141)) (node (lf 1405158271937331252) (lf 9298275992726942973982) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 7231871352502177021966) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 1144021519950659638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 1144008871808450604) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 1071946881670430756) (lf 6375989279) (lf 6375989279)) (node (lf 8523817057) (lf 7231871356900223533078) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 8707754997987748134934) (lf 1335429)) (node (lf 97318121824421) (lf 139648916504640) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 95662746632238) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130512369932877872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3211577) (lf 134152230699056) (lf 900812293645844612)) (node (lf 8707655931444491223180) (lf 9371657643955939688476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 918834384776822838) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598295112) (lf 7674476113383164837896) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 3422740499) (lf 3342697) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 9150593979034708475980) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 1597608) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 139649252048960) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 9076680867865308987406) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 96768029491236) (lf 4630585349)) (node (lf 128105521225897) (lf 116559171977294) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 1116988373153202222) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3195205) (lf 134152767569976) (lf 81000834017453136196747268)) (node (lf 91277957943850287122169870) (lf 7527082315773431414812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1008916274136809536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 7674521149379438624776) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537312403) (lf 3359103) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 900806791725056030) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 136905641074869) (lf 127552744914956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14966579343) (lf 954858789453594670) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 783720897457799212) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130531059349127182) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 135249460641806) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 9076590809066900946982) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 14362001443) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821735768159698950) (lf 8264961099116549947444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 13288824902) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239499) (lf 3440975) (lf 127556637229126) (lf 3154239499)) (node (lf 8781442908838841073806) (lf 1134992876326354972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 139646433083456) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 8781478916191355863048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044238822162438) (lf 10940022812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 139654889193596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113038991888536552793096246) (lf 7674521152677973508110) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 55528894341157) (lf 100066497511478) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107741) (lf 1008900880973955116) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 114359142055956) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 101166881374256) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 16912769148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 16846225512) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739465) (lf 3440987) (lf 134156257230956) (lf 1006739465)) (node (lf 12282405043) (lf 136349911810076) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 13422411848) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 134149546344456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220745) (lf 1008893184392585246) (lf 1220745) (lf 1220745)) (node (lf 1405189058732695604) (lf 819754099502661684) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 999917328870719638) (lf 698136016963354636) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310192311) (lf 9076545759876487626766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10846928735012479320070) (lf 10939383872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228243487) (lf 9371954890327439704108) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 891803996086911014) (lf 15101321375) (lf 15101321375)) (node (lf 8389599297) (lf 8560036930209727168534) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 8560226081394077073430) (lf 1335431)) (node (lf 101716705222823) (lf 13422362691) (lf 101716705222823) (lf 101716705222823)) (node (lf 1728707) (lf 11677466670) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130531061630828592) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3391803) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 1433647) (lf 11275567132) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1008906378532208694) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6124958618387998687240) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 7822230222052832739358) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027423944) (lf 9372081008709192351820) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 6789194529629104635916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12684861581) (lf 94568939372588) (lf 12684861581) (lf 12684861581)) (node (lf 417835) (lf 138549740404814) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 8707754993589701623822) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 3211543) (lf 107763145932836) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 639043) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 116559910174766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 13153894427) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3342661) (lf 114362363281476) (lf 95118293049477)) (node (lf 105015240155303) (lf 7527091322972686172188) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 112155421147200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147990677) (lf 3211649) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508503) (lf 963857187447767070) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879364) (lf 9372062998708729348180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134705544077493) (lf 6124985643284297842702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843359) (lf 98966985769012) (lf 1843359) (lf 1843359)) (node (lf 2056347) (lf 810742495222071340) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130538755930636302) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 6493992585651732906004) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 7674737338654227218470) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 15033172003) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 1008905279020466228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 3342673) (lf 135253218738246) (lf 3154370575)) (node (lf 1450033) (lf 918820091125661724) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 1144030862041055296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 8707745983091911983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 1134992876326379548) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 116558836432926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130485978969063432) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538359) (lf 9076473702282449567758) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413531813) (lf 1008906383028650038) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678910) (lf 130851816718356) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 7674728336952530599984) (lf 13355901063)) (node (lf 130304007577771) (lf 17046683715) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 139650057355316) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 16375832692) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940873) (lf 3375457) (lf 5435940873) (lf 5435940873)) (node (lf 16308953267) (lf 9372080982320913285148) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 117661166649416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017663150) (lf 9003074032256896827400) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 100066832941110) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968232630) (lf 7674638246268285353998) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120685952352403462) (lf 117658683621440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 7379508373079091216430) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 1729450434685042752) (lf 7674638250666331865110) (lf 1729450434685042752) (lf 1729450434685042752)))))))
set_option maxRecDepth 524288 in
private def p35433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18402d834b1682070c584913b030e0f7c59e85d3028206921a5c27308420fc41f4839d07360e3c082806100b60d2c60e85e1227606ec27d8c191562234c46a80b10b7220744098c15108a23d42e78fb8869704cc13983e907ea0f9c081810500ba017c030805b010a016440680b11076337c1a58a051f763d3c7be8f6b02c624fa7ddc5fd0f7606cc7f682cf0fc50d2e2fe87bb07ce0e6c1c785e10b7213ec46987e10fc60d2c40e867f06ca21140ca812702fa06cc0b18cb71ef9337e210839d07360e3c6758ccd0bc244ec2dc84fb19be234c46a85cf103a204c42288f51f7306542c881270a4e155241dc94f10753cfe4698b47927223fa4a7c5fd0f7606243f087e30cfe0b1c16181b91ee2058c65b483b97ba0bac5cb480d8266040c02e805b07d206ec5518a9b05d623b2099c27307e60fc41f483f50206041404380a9015e02cc02d8061101a04cc8ab480d88420e741cd8b4116722a3c2f0913b0bae061c27d8b3d11aa050440981a50aaa23d41f18527168e16dc2c841338266109e0dd8ab082673cfc02e806100b601640058007000206ec568894f129644ec56684271176203441d81331f723d3c0b78f409f7306cc07391671f753cfe2fe8f3e9e8b129c0534f3f83120f9c02e805f00c2016c02c800b000e00040dd8ad1129e252c89d8acd084e22ec406883b02663ee40dc816302de3d1449f8f3e9f7306cc07382c11f72459e09d81450059458e12982d8a27717842d984fb11a6207447f8602998b173c2aa4cbd8d0a32de20d846684e709cc1f48cd29283106c49fc68908cd23a659d81bb159520e60e684af8d120852139c4af0b16127c210838f0206041404380a900ba017c030805b010a01644748273227620e41f983e9127e06fc59c493f884220a465c483987ea0fa441c894091db40040d98f8090731eec1f983f107d20f9c5a08a05196e2e3c5eb8c1d0bfa0bac12987e10fc60d2c891867f18be0da467486a50ec6119c24c48298b92146c27044a386d24582139c8e9095e0fcc1f48273198a2b840de8b4e84e7128c47484af0b16161424f842107e60fa41fa83e7073a0e3c08280870152018402d800b000a000465e87bb04e602dc4158809117210a432186470f8a24bc40e88d30a021bbc8bf42738152021c1fa83e90842127c4748cbd0f76128c2c583e70206041402e805f00c2016c41485f50b921f8c1a584e70dde1b14280917904e520a6054808707ea0fa41f98421093e23a465e87bb0946162c1f38103020a017402f806100b623b43f1834b0dde1404469881d04e61b148bd4273925e21d42c2839d07320e3c41c8273061a1f12251c8e9095e0e3c0818105010e02a4030805b094644ec1f48cc70842127c8b885c909ce138428d8d050dc22f7a251c087095e128c05481050206127c474916708420fa41fa805d00c2016c4a09163103a21d44148807127e1ff241cc8e110ea12bc2c6858507320e3c0058007000a00048b08273016e20ac4048839117204c421484270c8e150a8bfc7e30bea23b62fe8b4091d3162c02d810500c2161430188ff103a234c28086ef00ba1634474856307e60fa41f3917f0f7623b28bfc3e907ea33c28bec66522a545ee27385d715e132f667585c909c2146c65e5171a2e245746a551799272234a8bbc8bb22eb247441d516780160004321842922ce1b2248cc925123145ce3848740a2e3352c3708bf4928333346a685c909c2146c683488d8b921382414c399071e002c00280011051206e40d888c916f24944a04829905222dc05b84290c9609ca8b1c58b22c545be2e583dd22db1ee43e6516b925a22da8b4c6890425459e48c89251171459649c88e891db23b43f1516391a623a48b186ef0a0123b62fc85fd167d23664238900902f205c46c4877926621da46bc81d11a6140240ac81511d90d2e3dd83e7072e1f843f1874d0dde0d2c28088931252235a8abd1571691458e2c6858b07e60fa41f387bb0fbe1f8c3a685f90bfa159c59f516180160024000864b0852076c8afc8bd11fa21928aec5d509cd456e352849ca2b3222c4948848a2af06ec56c51558d4a1eb23efc7bb0fbd454e00580010c7e10a43499151916e24b4489514f83120634076513b815e441408785810b0a20cc89d84faa29b1ae4372514b8cfe1be28a4c25305a9451e33c86a6a28b094c36f81e305291ac630c877c8d5f1abc30c86b0a287189431586f8a283186430d86f8a27f0ed416e513d839e07441e0513b9036236a89cc253053144de434892b116944d61738bdea267129c2d751318f720f8437087cea25f01bc04b801301d944b603b80eca2570fa488a5129902e20c408751279152211e4998846a24b0f6412982eb03be448c26b8294a247077c1ec8292911324cc4445121883a107c2d7511f8a52150a88ec5290ac9446e17b911895bb0f2c1e48adca233094c1ec83c0a22f06042e28194980b0fac1f48c04a22b0bd41a451138cb6110a888c85d0e0324ac43446ff8dfe188c38040f181e2006c07948b1903622c2442c81b110924ee15b893b1103247c440487d927221f2887c52f0aad24c64998930a21b01bc076510b914e442649c885090b3241c42c4937927224da883c3d90529206640c884ca20b060405781972207043c880c847126620ba5f3c0af01622f9a87fc4a509bd43f668c85071a55) (ReplayFast.packedGroup 6 0x15ac82e847f095e186422084cd10112046081810500b620447d382c1210d20de4968836923724ac48d48118d12040c002881105822c2602d8b08966f36ec6dc85ae96130164257847f1f292a2e4338912936711fc25748bd8cbe0154220481180b21a24257847f2101128e47e88bc800b001419b8103010e017402f806100b2128c4d98ffd1fe2073410a820f0d0e1a0c33e8217043e406c80c90151fca204480249b3866e0014251805d00be016441c8ff48947128c15f87e490cf24b442f48118f26029a3f2c06100b63e6a251c0591072017c02d8f75057f06cc0784133890a02de33d84ae814f199431f8009000245f434980b3122e076402bc81110cd002e0c680a6800b0cdc0028057001606fc29040578206041402f806100b6421c02b80b71f320b0482f40b780b212bc344906480af1084082805f010a016424e80b720c9002e005805700b601740998f58857702c40598aa88267017402f82c11fe9015e005800502de05d429081c10c0e181428f8421066e017c030805b010a016402b8499026602dc7b8413380be0184160906080af108419b805f00b6021402c841b1612015c0b684a308ce008c0c581211b3e188c25585ae80af016402f83371612106c02d815d0ae63dd42108133066e041404380a900ba018402d808500b2073415f82c305762a2c3f282eb042e015c016818d014e127c56380b1016626cc5574ac7842e3e347a48ac71ec92c268a782c101da0d2c011816d127f15ac404cdff0b5d002e081805d20020cdc08180610016181c30290850206017c02d8059083620240b6846700461a240768f6a901315ac02c8a8f1c3a16bc7c0834b814a03b2005c521000b108419b8103020a017402f806100b6021402c80050696002c40681b302c620247cc882b88361182406cf5705823fca404c1b302c6128c7b9400b80163ffa1a5c1bf0a46108402e805f010a01641a588091fea100c0c482c1037217ec25148098842017c02d808500b206cc0b18f7509472a2c1018223196e12621a5c1030695002e0d981631efa25047b540058842040c08280870152016c02c800504c202bc00581c10b92128c27084a701da3e9a251c51b15b5002e2108337010e017c030805b00b2070c2eb800b1012138425380ed1f323dcc34481cd0426128c25748098a46070c19b805d00be0bc42518ff50bae061c2568421010e017c030808502de05d40d283ab07b620247e1849920b22b1c59e4809810a016420d84850486072c404846702da186400a81f09013175c0c3805f00b601642b8856b0b5e129c0768f74894712b4210808700ba016c0428059039a0b0c160821f0446085c10188091eb63d747a58f51094645f2404c5d7030e05bc0d2805709320eac20d846702ba15c42b591330059002e843800b0a4512be20d84628017070c02e90010bae061c210805f00c2016c042805902de05d40d283a3074e0eac2578a8b209e0b54340800a895f12b4210805f00c2016c04284af04062c24005c5d7030e016420d84670ae215ac2d784a701da3e02002c33702060414054800b000902de1118a8a80171724210808700be018402d808500b2002c05b84e1083a129c0768f991ee60734344821308c6088c24e40b78a362f7c1758b988017108402f806100b60164406800b210623b4828400b80b2018402f805d00b610844068809151e17243028bdf016e094c262800b227120267fe841b127d02de02f806100b2421420d846308c21a242b58df10b5d002e030805907460eac890908508c61a0434482d4800b12b421083370206041404380a900ba017c030808500b2002c00280010386061c0c785d7016e20ac40488b9085218fc3258b3907be06940b78b3705d62d1c27482851fcd2d1e2918a8b1fe212147fb4a8b839a2a2a59bc05d00be018402c90871ffa3fb459b88ed883623b259cc05f00c2016c02c8b39210e2cdc2914b398386175c2108b4709c2129c0768f991ee607343448b3904252d1e29182f1167241a459ec485045e40ba59cc2c1042e088c7b34b3791a612148484b09a0e612647e4821d206a2b1e1859160951f453c6d04a8b842619f43448498940b008c0b64851968e21424d9ca8b154a060c2f881a9129f13ec474c81710ad234e0309084901b20a428d880c895f12bc828483b8b0a180a257c245090a413a213c7bb0fc509ce35c86f88267040c082808700ba017c030805b00b204cc1f983f107d20fd41f3833704e60fcc1f48b4287370b047a942738152109c1398c25182626bc4d98bb70bfa06ec55880b1182a0e6c21984af11a620763dd82150d061a1c3f344af831206cc0ac802d04aa3d121cdc81d1fde12bc805427390760e6c139841911d224fe7fe8fed11db1a2423148e98366058c2308f7c884f02bc476827311d2109a476c1bb158d23a6057894f22ad234e7f9847f1fe120760d981631f2224fc7b74813839a0852139c39b102606cc13948139ffe11fc7fe439b9ef606cc7fd42739efe11fc7be413387e60fc41f48103020a021c02d8059084204cc1cd80a904e602c40df8b37160a2c3c5848b390a360bac414880d9efe129c076439b815e09ce0df81c1151d04ce09983f307d22cec1f483f10266305c1f483f3026609cc08183e9171a2f44175834b80ba016c4764273815e23a2099c13304e60fcc1f481050152)) (q (ReplayFast.packedGroup 6 0x16ba7aec6770d513d5e2878d248853104421448c1925623027a9c1c503b136e63de8db89e8b104431f8477085136ee37e8253078136e638585ae912b0c2c320803f03b521a61b98869125622526d0c73d0f95367e0b185fb037103462fe84070fc50336066801301a1337e28a810e9833173c21784e097cf1eec2fc87770fc12e0e0c183f701ca06ba260c7390e5218da25ec4bd0b0a13025a3c7b90ba21cbc3e74b098aca217e40a8854901b339c6a687ed1a951f362ea87cc90131ee43e587cd0e12195431b480780a610fa402c8210fcb003c40388048f1f1afc25544678ada16ba079c07f01e5087e3dd875b0fc2167438a40f3883615cc3428466814741dc3c99098810f10143f340098ca210f2002c64103b10006081805d00be018402d8059000a028c7aa8ffd1fe20b040e6893f202a03cc80c86830422087c802879b000a0174051806100b2017c7f881031ffa016c7aa82c1127e40540e680f320321a0c10882171fca190400080090dfa1ae480b826f03b2217c4038913010e1a5a079c00500ba028c030805900be3fc40818ffd00b63d54160893f202a03cc3c7821f0f3640123c7c93f202a073410886870f1e406a079c00500ba028c030805900be3fc40818ffd00b63d54160893f202a199437781cd01e60844107868720361f4c0db8bb30bb70e0c3d641b788021f7a079c00500ba028c030805900be3fc40818ffd00b63d54160893f202a021c0048001042e2c247f240a3800a040c082808700ba017c02d808500b2106c0518fff1eae3fcc40681cd0d1220e449f8211203e085c10f8fe7200e1e6c2ed80f301de119c00980231eae06dc0da9021183205f22edd01f0cca190400480010fc9028e02f80a3000a2022051c00500ba016c7ac8b47000a2e0c02c805b00ba337c07780a50146008c00980f3036e06d434484af08fe106c233914f039a084410f82171072021c04281bb02fa2f9c3bb86ff1bc23fac2ed900e99bf0b041618f5c983306ec5f387770dfd2e0e34481cd000a017402c8b47170624fc108821f1832408c3cd900898332d1c02c81cd0d122e0c1088217127e0014043805d00b600240008c191eb63d2c3328b08983301645c180f30d1212bc23f8b47127e001402e8c192045176e011801300b21a2420d8467043e06ec0df8be706a215a41e085af0bb6173c29045db8046004c0a4830307ba458425685da98330014043805d037e40343329153095a14825f3c35d0af20bdc297814897072d1c160800500ba016c7ac4b47800a040c02e90008a9b151c2a685ae8a3b17fc0e14005800a017c030851d20c12c2632087e58d26244c403885f03b20984176451d800a14743f24ac78d0e1eb249fc1cd0cfa088c10848038cca1a5228ec0590366147416080f28a3b001428e45718c0a148a266c02301d90016266810500be0014832446185fe0f02053c5cf09c90016266805f00b63dd44018175099a106c002805f010a01640d982bf01da0d2c099914f058a0b1c0098023004a029c230857108ce1a1482d90690f2641c22b8c5710ae605a449f87e71712181c3f78b8288c304cc20d824305d6248c49f8467161205b2053c059036603b401280230026200c15f82c7058a04cc0ba84cd08360014043805f158e2d1c233846102da1864342847f06b60bdc0f7906d20d241740539030968f016409981750ae605a459cc7ad170d2b1e02c81b301da00940098803057e0b140998175099a106c02f808504860bac4918ac702d2119c584c6190d0a07c4571c2f706b52b1e02c81b301da008c8a7834b02da24fe2b8893e9247181c29085d70385200e266810300be414a266c4cd0d12200a408c867112d133640884cd020a016c02c883905823e9a408c4cd020604148434803883601640b48466899b1334344881110062c22408c68908360164408846691332f9c57180b31555204626688030d120164408816910712046002808700b605a40e680591022084a3f3c7bb0fcd2046175821f02de2b1c25680b1016614840e08aa090070b0415f44cd80b6040c7c0868902060164257847f099a42023acc91d1131133602c86890836119c15f82cf0ae6157402c8133000a040c04381752122425431f866520ee42643c986931222200c49187d30eb10e6e3d687d31969001619b8103020a021c02e805f00c2016c02c800900020014266839b20223d548058ffd1fe20b040e68215041e186431186630d0e19f410b821f203640547f290050c821e4c3498913100e217c0ec826104de204480b439b866e017402f805b00b20e6c7ff8ff3101a20e21cdc3370736017c404c05d1fe90e6e02e805b00b21a2441c89b307363fea266c10500c2133486784cd10122ce259ec419039601540164b3980be018483048d38a5e16ba404c4cd000a0cdc081808700c2016c02c8009000207344048215041e186431186630d0e19f415f8f911efa3e947ce8217043e3d8c7c486410f261a4c489880710be0764130826f1f3e204626786e6901313343f282c1099a147608188d2899b001419b810500be016c02c88091072133415f8f72899b0cdc41c82bf1ede367c6ce847f083612bc23086190c4615c42b584cd0b5e130c25580130881133630384cd0a3920264088005020a017c832805f00b63dd420d833700b206cc076834b229e004c011816d0ae2) (q (ReplayFast.packedGroup 6 0x6420c9c181032510b6208842c91ef0d9c89541b1830606c20d6c183035906ae0c181aa83ff071c0ff41f7838e07da22ac41308a907ee0e381fa83f3071c0fc47d78f661f5a459c2eb2289115e209845690b722cc42d484f9166213a419c8b3106522964838904904f2294413480f91fa203a463c8fd118d210e47e8842919f247c4674831923e20c2445c9291115227e499889e901724cc40548cd92662332383c9390e0d228649c88a0823324e408c488f9272223a46ec92511b9200649588008e0f24843834617921e185a47ac90d0c2d164647d859091e723dc2c848a391f21642450c8f30b21227e47a85908743228c1d0483591420e82405c89f0741046641a8118801f202c00748019002003a407c80f001d13de340845e80cf019c27b518f80da463a1b0c41b06c10cd620d8334a01f072c8074fe78f7a3f9a01dc64500753ee60368fb88fc717d43f14d9f8312367a3c7c41d0f1d1f363dc87cc970717bc5c148078832201a004c419001104960c581248e2b1ef438a425f839e097a3eec7bb0fb91f863dd87e08423073410844ab883a12aa0d2c187034907c60e581f083df072c0f741ed839607b2107c1cd041d10fe20c843e888b106422246c38f7e1b0a3e5c7b90f951f263dc87c88f8f1ee43e3446588361192180c1d1060114e620f8538837306240dc47cf8f721f3a220c419088110f620c843c8ae71a142b94be788022f9a068c7bb01a120e60408838917b106445e51318baa44c290dc4d1088148661da83af06b5485e2978574a42b056401652138442025a8fdc7090f0907f633581c723f607f214ec073039a08841608210852f0a5c1d3829ca4231a14257520f80ea12ba906c023018d482e03a92098d0212ba903c6b90dc546be32b91aea2370ff488d484d909a0e8448388a290e722944395205894e13927b7c1c7054a3dba901cf670d2148062fc8086a3ff106438491710dea1e128fec7931f8647ee7b38692a3f345f434851f7893a12ba8fac90111c724cc47151f3806e022a8f8c1a70385449e893840ea3df36e42d781210a71153e08e85ae8a93153c2a4442b882210aa8f6c1c703f947060e3866b238147ae1ee83c0a313071c27b82af231147a633f919a842b01f40e68357042915f60e3857ca3cf01ec65b51e58c7e1994348518d8a82463447151e38c7a1e5480b51e18d7616ba4a0c0811281477e3e18d5283b3076441351ad8c761a422b7c56f235915ce20d807f0ae61192810c0692041477633b86aaa3b708e435551d9a3921aaa434c33d10d23f0a80fc3430abe407c8c7489d927222741d051d7857a0f028c5c1c723154756384877aa3a719348cf51d1861e14f409a44f78cda13dc22951cf8c561bf28e6c33b231d406e03486732041118e20d867b0912118a493c1cd20351d5e3ab892710e5156e3b5835e8ab315642ca855aa3971dac2bd44438832110a8e4c61b0df9471e0228096a38b0e9c16951c382ae22d441ec92b1079281650280ea8c1f183c30591c1867607f28d7c419009e46ba7e1c1c71f8546fe13e82f0a37b1ad436651bb8aba1dfa8dcc11502ad46de0d980eca30b461446351b583663f928d9c05f011546c6410808aa35f137422051ad8ad216ba8d5c19b009603228d4c75b0c6d469e38683c0925b0d441aa83c0924f2294493490b925a242c30b4213839a084a8d2c09d01dd468e01180cea343071c02f8fc38ce63f0a8cfc6b90dcd467620880370855466e35c86fca33319dc37e5197908e214a8cac25b0781464e0d18148a323071c339834303f9463e0e3867503f9463649989010c05462e15181faa313231c8c281faa30f014c0be5153a2a621ca817c33b0f320c3c434902e922f022c41388a5122e1a4213ec28704fa0f028c2c8fd10e1460e2cf84dea3031374065517f8c761a4a8bec8c1122115f615281fa8af715ec2ce857c91db0204476517b8a5e15e28b8c7090cb618da89dd13b02ad444e20c9112a2d301740ab800301154586025819b1fdd455e1a1902ea2a7229448b868ea277210446246718ce2157c22a5095a02e018448a90738116209647e882486c31a1403a846486bf0d7c1d68360a0b3193c3d186ac912b071444a502f838e40ba827c1c7067a07f47b38694a06b071c0fd8f7d9efa022a817c66b00d207f222fc41b08bd40860e38115067607f480fc157123b21bc420c91d10810cd603d846286630cd41d28330a03702048b44c63891619443534bc7978e318c1ea8bbe978f0f2c1e283c7178d1d2e2cc859308021f823a2c765036d1bb63a5861d0e891ba6376861b0dd11f8e1d583a30fc5406628d85c909d121e648f8878a02f19a4349501584960ada807c65f03e115262a485aea017027406350078e121d0a802c7090cb61d0a7ffc3fd06b13ff63cd8fae83b3229448b403b838a00ec13781d89ff7027406547838e121d1a3bfc77f0c4a1e0a7fbc1cd042b1a1c10a4ff381de095404e829a912724a44494fef813a03227f5c18d030e03227f3c5310e293f9604e80ec8147028c8484fc9839e09540164fc3867a07f27ddc01f0c6d3ee633a84538826114a7d2d0fb0f3242e27cec41300da11527c8c2f707811e363c690b09f13073434186369efb1c0440f4f7b875216ba443c925110d3dbe34881fb1ecf1c0448844cd803a1332472c92911c93d8e31b87bd0e1e) (ReplayFast.packedGroup 6 0x4df415382a31c094df62d685a30b3616a46ce82a5166d4dee0c6818901e94de68a782d28483120c2408240a4d349a400248f98ba20f7447c5377816a065a9bac41f083615da9b9c5070b6a02d40cb92cf26c94dc632b86550aa522ae44988aaa6df1efc9b6c6bf0b5d4dae0e781cd05a54da62978554a6cf0ca49a753658b6a4c629b1c72b0e7618da9b0c6250c321d1a9afc49d092a19ec65b535d8b724d5a419c83312114d6e22c8492a6b3196c91084430182069213cc5a50b3e15e213ac279072609d29abc3d3015e065a9aac5d30e5e4d4e1f187caa5574aac2d7531b8bb24c6a9a8c13f06614d261e382e126914d3e32e81f0a69b0dfc102823ca697101416dc7630bf21f8216bc2db075e0b5a9a4c24b04ed4d1e29488a0a68b08041af5343805a18bc25553318eee4cc29a0c1410aa924b64968242a67f17d499ec405084d4cee37882b6a673233c42b493b8de224ec3eb53378e3e0c5a99ac53702494cce2ca8578a66305a41ae532f815209c2996c65903d9221615b888509fd047608e932b8e1e14e2131c26306254ca638892c6a64f03940d85325a6420ada991c7650fc14c8642c8882a63f080416a531d8d8e17043e2531b87c645b298cc4a1097d4c5e39887caa62b19548cf531384163ffa988c80f11e94bf62e583e10bea10048b687e1084e1b5c97e530f83be0caa986c67d0d4d4c2e397930891cf195c221481b9036239a984c3e1260f172c3e55305828e155a0d8c3f30bd605543a981b126070d24980c89310a94bfe32d8440a5fb19fc40452fb8a66049297cc84f11cd4bde32c81eea5eb04fc19752f383be0cb2978c52f0aed4bbe03c802ca5db23a427f52398cfe48e2975c67f0ef54ba6342845ea5cf17bc0aa8449129e06c2972c3b505294b8e2978552a5c30ebc14a52df81520a5a96ec58b097d4b6e472853ea5b314a42b052d785ea227296ad2cf09754b4e1e685bb016a06660978198a5a345048ee4885910a236a967c8cf10954b36342920e9fe308041694ec381ca2dd266fc0b301be0b8c0d78cdf1d6b20c442b4eb39fe23ad4036806b1d653ad67f88ec300d23ad27f8c05d00be01847f852cb808e07b280fc489203d4a2e948830d25154b1603c92c4a59319d40fd51eb8e8e1d0417b91eaa58f046c180525780f2495a502c1b300ee2812962c2cf01dd4b0e000808aa583101c2fe87e0a57f17d43f052bd80f6482295dc6770ca61aaa915c53d245548a62ae833724514ae68c291eca4ab01e492a51cf8c4a473a951c65f25454ade3868300a327012c8c952b58cbe015493052b38422446c10952b180a2197419481eea55f013c21f52ad8cbe015422252ab81421e3a954c825122a182a953c11d0a714a96315861b0e8d4a8e02a8442a5434544214529f898616ba431c86303b54a7623f8904922f18fc48b52998c7e4a628fcc66509d647e28dbc077236d4a6e328848b120948860299220920b013c4825299885610a42dd8529097e4a5e46788a2a5071944941457d8cde15f2948c30d25214a5603f80b6a527192c21452878cf64a1a948c64903b54a3e25286c2a51b0bdc1ae528b90220dca431c863026949962349264a51306cc03b8fe4a50f121419a52858cf61aaa941c48108814a063448210a4ff11c434851f9a3f2114a93ec42922a21a4293dc0410616076a93cc069067647b293bc65d03dd49d617b83fd06b949ce2c98578a4e31864257526f87b244e2936c147221d49ae0ae8124a4c708d4023807324c549a643389130d21499e03686750af90dde185889510220dda932c64b1ea6457c21552638cfa194c930c213042207bc88d81eca4bf197c0f7525d875e0a6292dc65f03d9118e03a8462a4b301d405b51a580ea122404b4863a2ea218a274c2c72349138e271859709d1232633a806d054a13ac4645257859e1a0c4095255859e40d2825d04b1fd1494e3348913122245ac4608f450a12114a928c7230c6d20d643c8834a49f227c480524d85ee0caa925c6870421492612d8636a48f049401652458e6e1cd422252438aa2111212fc6230dc5027e360809f04bd4906327923f8cf21e74354523d8b92182291dc401078148e68a18784a46f172c3e352358d0232da8e0c069238148ce4508844a463171c2aa522f8b92137a916c63d0f321a4a915c647085548a68f6918508a90d8e1d18362a44f1944220504b8abe412a8a2c33b228948962ce8608a44719e43ce91d4a09f0884039904e8d2f237445c46958cea4082305c6970c161a52910c5512225487e03a882a92731e4c49c501f80ea407a90ec5fd0371486e2fa8608a3ff129c00551fd901e21c28f7c64d0d5547363348452a31319ac0fd51718c7e1a4246fc87311bd45167dc912ba30a463a882c7af0e121eb2464c8c91f71425631e87990d2d2326464887303f5413e16190358d060842232c68908c9407e33d84649edf44848f74da18cfe47fa49cc66b209d24ce02f9034925711d484a492987a64412492c66b1edd24863358694923f19ac8fe490f8cda4622486c05f10d1241e036901e903b073440e49058832486a307c0690c1d23f620c91708ce3104c33848fb80da47323c6c78b0f1900160e2800491f31ee46d04195830206520d4c183035106be0c181ae8f8b1ec43e241dd838a07720edc1c503b5065e0c08196833306040cc41918302)))) (q (q (ReplayFast.packedGroup 6 0x16c2348e79235e4e8c73c806727b9016e033805b15164e5a02dc05b1c36033c0848e50819f4e5c067817f09ea386a067ce1b00f613d202dc05b0062362c73c806700b600d401b80f5019e379a07ace7900ce061c0c680f480b7019c73c939727ba016c9cb8e1b094613d40c484f180f23f92251c3bb0762062416a80f109e9016e9cb8e1b1cf2016c32686b909461b8c37284d7052213c473c84d70cee1ae437e829f151e0b3c27ac10909e92a3e73c84d7095a01840848dfb27e24b2489b929289e3042482244a39cf24e5c0338187031a032437080c6892f00847dd421189164e32033ce1b00224ed4026804f005e016c73c83bb0762125c59b867d09e22a3c6ad82d90422089c6cb80611b52128c6ac808b1b3a207c4608066894700449da804b094536a607e8da49b3b114c83988649b2f03f46d64d5b802205fc9da44f180b62cdc33e8011276a39e432686b909e12cde6ad8011276a39e402d864d166e00449bd80fd1b39356e24b8011276a013c02d8e7903e6017c9cc8d5b26f638146cb881f0e0215f40fd86751cc1365e017808a9ab700449da864d166f1ae433b84f189e21ae400b80190752166c6f786f8951f00449da804f08d22a3c59b846f08f2394259bce3908e638f2547c4d70a3d13c637180c30dc9125e02d80110266042473444538c9649ea02dce79272e016c23491af272a39d202dc05b1ce9033e26e8fea80b7033c02d939708a6125c2788a8f092e106c9e69381009e356a278d39700b6033c2298497083613c49e6804f1b2d13c69cb805b019e114c24b8e79031606346cb8b3d166e41147378e191bf619042784d97a29e356e7088d5981fa36a259bc6572539125e73c93f100223faa229c0cf00b64e5c73c8453002201ec9ee84f51c31114e24b805b08a62a3e73c83bb07624de49db4453892e18fc2298e1a95174f7473c4453a29e03f46ce845309e3017c492449780b6106c9cb93cd009a13c4040849689e302049c084f089eb03f46d844f19b6603f470d44a39b8203f46cb4497810a0eec1d8914f05b24a0441c837f048d114e2d685a30b3616a49d3417f83123f92067c0cf0022042407f8a8e819f033c9cb817f1cf2061c0c68109018e128c8af84f082ff3fac9cb40cf80b6106c9cb80851cf2061c0c6802f006e00d401993cd02fe137406782911bd505fe6f38dc50cb24f7c14881f10642091202dd397092e05fc02d802f006e04249f98e7880b739e40c3818d00b6042406493dd018e13d41308291117e114c82244f5895a366c9f840f58522031a02dce79002203d427a84ad00b645ac6cd810927e103d6026801104c2016c433800501fa4e4a02dd1b1031a0624030805f00b603d227ac187019905fe0bf8e1489e312b426b84dd1c323d1470844a39cf2098414880051bc905fe0308e79030e06349f78e79030e06340bf80c927ba031c25684dd1c3209841488e111e8a379445f845380ae00120bfc6691ab602a40bf8187009e01349c58e111bca13c40668261000a217443288c10946114c22a84290942179c284929889e3013c70886691cf2135c70c925322e1125e9cb80851cf22a2c70a8e2100c2125c01784f0892f38840c3818d01924f7426e93bf092e33da278c6691ab602a473c817f030e013c026938b1c2237948fc8e1909ae0334130800510ba219446084a308a6115427a84f125312a2e73c85ad0b46166c2d480fd02122a2c6ac8b371cde4fb49ee4d598cd239e40c38d5927e23fac066802f009e01341308de70c8249a26acc66900c202a40bf8189006e479431f8913122245ac460842908a6115425684f509e23fac94c80111fca3562545ce79030e398472884d727ba4f4c066802f009a38e41308de923ca2a2c00253f39fd64fc626b84dd1c794fbe0178037006a38446f284dd0522033a9f6c011229d37be40485a307621f826cdc63f0851019e6cd80671bdd4fae23f938ca7d311fc9f3c4cf11794f9634086fca7bf01349ef53e38516135c06653e199a634bc3f88d2aa7bf196414881eca7bb135c7f553db8df20b729ecc67f0df94cb6142932ca71f111c24c48638aa24e3a324c6490622218a9ebc653045e1aaa9ead1111ea54f4e02784d11fd54f461dd83a9030e063406480cd009a0a529e7c045018d4f360c5818d039a020401653cb808a03229e4c2c701e14f1e1758992a78b17c40d753c380de453a9e0c5a30762109a9dfce1909d63852940c08125014ef6454840ea777061c9dcc18903854ede340919aa72f362c9cb8e1b020635a29cbce1b276a01bc9cb8d8aa76b362c70d80f9229e36ca9d9c579243d4ec67208e7508da395a4f8c40d13e14e2632b8049091a4e229d7c0e11aed2dc60588b70a75b1ae48cc53ab8316063420c804900594dee1dd83b126f54ea61c2823ca74f453c59b53a58e461c529d1ce4108f239a29d0c21d0d514e7e30481c2a73b1c8c3e5537b85aa4dea9b3c05126cd4e6e6b493999c8211bc72b539781f236ca9cac47b1c81467e32b919ea727453c6cd519f899e467a961c03125854e460308454a71f0ca40a44f898d723e229c6c65727114e2e31f86411c2201546f25389899e11029c3c72f0f954e1631186ea9bef1cbc2ab40f59b5a03d46fb53838fda2ff29c0c18d031203d616780f4a6ff03b416c537d80be15f28dcc05d237126ee15289ba9c0b) (ReplayFast.packedGroup 6 0x203463b940b00794c461da83a707764922531c3b5074e0cb2227c0e7005900f601e8a65089e297e310861b27d9113e20287df0ec21d14068933d015a507c2ee859f0b260f2c5fa8451089e096c36188530d8a211c498939515e247e49c58d370e2e16f43e2452b8a564fea35bc2fb0e2914ae4068c77281614aa296c32d065e01440f6452b880a02b437a86f708a21a7c25cc7350f5d11465328a610c6d02b617d8727043d00f69e880ad0079113e69393b716cd02b61ec84050f764cf43ef85a3227a299405686d90dbe50d2056c0d1080a1eeca1781c2807b4f44a1b86c5080a0f2c3d887bb267a03442d185dd0bf2446c88c941f05e6349c68a8b67007a12840708509030606bc42988571016205c35b84fe807b1ec45318a5f1a4e34546548b671a82128407085c10a1205540c181af1bce214c2278451119a24c444f931909721f14296852b007a02b43239310a86f4f44a1c9436a4031d8c90054398c361864310861f0c3a10143dd933d0fbe168c2fc911b0f024fb639a93eca86f4f4499e85a3286d509e2909407284e1112a1bc3d9080a1eec89e8253267a1f7c2cf86c314ca50d671093faa85b0be401653d1a7a2094c1ec84050f7650b430f86210dbe07aca17829505360b1c06180bd038617f40dc9215286317f40af81b8a85b1bd437b84050f764eeca16542f84a60f640c385d7018a446414d831b034950b65329432a7a31bd420293d1058e50b437182850caa0cc49a881c3285717f4a15542d94ca094c1ec942f286207ac327829b285a0cc2a18c6f50dee10143dd93bb286550be9e882c70a4250bca1881c2a8670f6488c913d05f618daa18ca650dea1bdc1ec84050f76061c88c913d05f618dc0f593510e6a4feaa17c4050bfa4b040dc80f302e6126a9e8c6f50dee094c1ec84050f764f44371865503d60cc4149942da85a4d440e1542d809610142fe819b1fde50ae0b781b8a7a3094c1ec926f052a4f440e581eb22320bec5328636a817502c63b532597060fdc992434185620d040d454298bae06929fac77527e9509ea038011009232dc24d542584b20b72a11c4050f761dd43b79248a8431fdc5795249a27a49241e04b2f993e0384597541f87da0fa45974bb985ca0b9c5dc541987d65062a0ec07b0931506e03c8212974f1fdc5d3541987d230228b1c40522c5505e0ba8e14a82b0bec1e0541381be06ba685c15503512bae5758e511a15504630e86190f0130ce9bd833296ab2d5461980e116292d5606f80e316a9503e885840e9fe701bc7f9540d809e1112a05d40319cd50263878636a80f12742498075196d083e039820ea80b4b048f480d0a8070e249fd540181c217bc0d753ff85ce2fd29fed2c127b203429a6c3d905be0b945d28c4503be4d329fdc7f71a914fe62fe84070fcd4fde37b8636a7eb1dbc31b53f381664c662849318a6cb1b1c9b253f18166043a9f7c257251d4fb63d787a90d3e38829eec5eb035d4f361ef80c505314efe37a928ea76f03840d753a782aa4e8e2f581aca73f169426f5399828e15629cac5c526ad4e4e2188660a71b10bc2ac538b87b604fc9a887af034a1a949ef53818c6e4dcc106835aa6f70ed414d537986360a6a9bbc1d304e94dce3af87690c6d4d960598276a6b30adc43e88a6a6a7077c123534d84a60a52973c3f325cd337e1fb8cde9ef717547bd4d5b8436356a9a1c66b23594d0620e9342a6630f4c9b9527f8cd249fa929c65b24a544762ef911c951f18f4547532d88024cc298ec08d26994c162979340a5eb141c9b252f387b64bd28c5c3d925e50616032918a8233061408c47078f6a1c1a972c2eb25c94ad61e992b4a3470f748d1507387ae41ca6d8c0751b614a4e0219292a59301b4964522b808248aa7d2c3d5263919c603586709bd73e943c58793216d0c7e32c8dea82370c7c08d4da98cb636a292dc05524b54bbe2ec935288cb0204232500f80aa403a7bdc7b9099e130c7bd916ca5cb101437b820322914ad62e19376a53b170c8939376a53322f48d78292a4f70f740a3873d065d3ffe1008ffea4d317d420087e0a4b30f1c173840ea4a710f42eb9358a48716fc9ab4e518b86394290ec2f702c20dec8d48e15059e03426c5cd8d1b1616ba584cb090359484e0d78eb502213fc61fe8ff0a40712842dd8590a3f3164c2ce91b18e6e4c128d4c16107fe0d628d1c7310f9146261da83a503be0a528afc2d505b20274977513787b24b9419650738b8a065a7ddc49f1c793d163b187a89cdf014c2a488e69cd31b843e64e6182820692728c0b1032d38f62f787e10fba0f9c37792ed035d38e61c587ac9c431d848d44e1998520b9465c4e15880e4872708c39f07d20ce42074e0587d20b84125840f07420ce619c82b09bf701cc9094def808e08b49964deb809a0a440f844d9899213642d74de9836a101407846f38d6a1bca6f3c5ef129e06aa6f2c0350c8224aa6e2c04b0346468c8c9411b82364ada6e0c05f231136c624391c6851f196414781ec9b53014c9214d9d891e49626cbc6870425356e03986872569356635c8b378d021be2547c6670f161a4a545c011095d243e217849c89eb480c0fd44a3867607f207ac55f194d016e02d8d69272e39e407a93dd030e168c2cd8189273d05fe0b9857881eb004402293b4819f01b448740678086192c7a9405ba72e)) (q (ReplayFast.packedGroup 6 0x96416585d924f606940dd804d03da08047ff835b029605940b4815b0e9a00b4524912112f2295429485dd07da2c22165c2f7030e0f6c55383fd0782446c09f837b06564bcc32e8d5114d6508c1ad820105965082a01cd4d28520b240dd881d28ae507c5b39459280649645fa5459a83e229c88494011a4d515e977873b0e564c6c36b8ba525ca1142a2ac5091a4d51460709128903b311416481bb28a20bb440e545381e23de2a28d42905924c6c09f81bb07b617640d2828b188a20768e48b6701e2037c7c042c9807a2a9c40e94511a9635341bd82f707ba070c1fe818902c246a41e082c91c29514640e803d154e50a46a682f707ba070c200818901a24b041e086c127b1512e8cb8e50903b20741c28ba4a8874484404534d8d0e0b5240ed403007a4d346a5881d15e14fb637b86f5101120761e493ff195220741f493bca77310142fe91210c6e03a437b82dc903b21dc42383dd27fe2fd45789377015e12e439e814710394d369f6803d154e50a4a218ba5269a353453292e50dae1b7420293b92865510ea018af107b250a4734943d879232a468a912787d2449c7285429807a352a9f6d3ed007a4724a0c8d4b15e20f24a1488471152500c207542991f24dde5fa92431a6d12e62ea85d1097120763e783310d8a4dda295c81d0a564fe29f6d3ed15e1504e0589102a7db0f6401e8d4b1cd24fb4a01cca906d635229f6c3c92392506420788a9108e48767288d14a42b14bc9b74be3875e0a6a553c7bb0f72354246bc40f24b20f2455344b987922bac728924317c50afe1e48e50807b500c15f84b9030e0f6c09f803d05ee4bcc195865d07fa0bdc3e0880d27f602b453287bb0e8a1bdc924403d897204fc1ed921527fe1f04181803d17ea32a468083e91a4e14340dd8b67280203844298857119a20c49f6810f2896345225cc4b9242a0afc3e0880d11ae48744228b671a4e44249dbc3ed28014e2e35287ae8973485415f87c1174a20349fd88d71952101442283e9015a349c884940116ce4b0406887610dea114435084b8a65f23b42bd52e782ce116c2bd52538b2a16942735215857e1f0418183d9007a20349fd8d010f761014693850d242a061c09f81bb223613545b38ca91a2a038425092e705b6350290ac7c1057e203469384050f76299412983d915e217145d282eb03be448c972829501521b14839805b1096233c98c8d1511661b64a194ff382e638540e142bf8f820afc4064f938f7e095c1e04ba787b207ac39a832c8683060c884887d0682227258ac5f12825057e0af921489b701bc04b42bfa3920afc26d93fb188a2fd43b2874504964b043778b6716aa4e2a26dc2bf05da47241e5941909b64fec6228ca916ce2fd45aa818304962c5446b813f174e214c43f93b70ec6510a5d3c3db0f6221dc405936505e64cbc68a4b1587961ec44228847103221f44548e0489b70afc26d80d091af2fd49ca8af0857f0afca1e8b55239250f458a82f7265a10049fd8745188a2d9c6a087650dde50fc1ad885703e6220415c44d5818a50a215fcc452392506415f8b5501e24fec3e08303007a148c1ec84d50dde070c6808d2716ce17bc2868b8324263dfc42b82ef102e077c280935108de1cdc9298f9289ab0afc0788b550f820c0c01e852307b247240e1813f1a02349c5b3850d17063dfc42b82ef1062077c087832b01520eb40d28593084d0afe15f8c4501c6349a15fcc4523921f04181803d079606ec06886ef09aa0afc09392c11a02349c57887630a1a445c6a088450892179c46b42bf8f820c0c01e91c901a2135429183d92582340469393d90cfe1d8c28686b908be35045d2844903be3e647f982bf02f9135620385fd0a561bbc0dd818928320f643dd92c127b219fc30d86b90d4e13546cf8ba703be3fcc121544f82ee0cc226ac4d50f0150f61ec82f728794cbe19585d703a64cbc0d25129a252215aa26d449089216342b3544b815250a2691d43f1706348aa24c50d089213eaa23c7f7188d51161fb81aea8870fc406f81a905620d0c19d907c889f062c17c911881d303a4227544183d2050c198542185ee061c1ed813f25e60cac32e942303da021c0269420a87f037c1fb93dca87b10043dd8189235205841e08e1504aa50ee03c80eea8734d24a1bc879109550d60698e14a85f2acc7288c2e89ab0f2c17d870907820cbc1248127056e21fc42384d4a557025424d41a183420314955542781de3852a10c5930349502e42580b1119e4c629f6c5c10d8e4fca9e8c02701d900f601e93fa962b0fac1f68b1489ab445ca10434d8d720a5201ec03d281631dc40684d50699207610a881d00f238529dbcc4516ce32a46a080df1a1547261728c44869b1d14a0c80d107961ec46228b6719520b940c180df23921d343b18d410bd605540d7885710aa442442c88811126229c708834d174a07cc35280951c0a090c0ef8bf4a39345545d24a5f8c32472226ac80d18ee502c01e84d48a57495c40e807d0371135626a861f14bd135626a852b27fe1bbc5fa8b67188a037c125938ba64a349a295d2c10eca136ea0c93ff0dde2fd4622824b1a4e038c15b887f108e4e540dd8af089ab13543528ba489ab1ebc39387ad0fb61f649dd87630cfe1cdc22883d90f761ae412b86bf0782509c17c831d0a720a6c2d784db09aa501a01ed3fb0a56) (q (ReplayFast.packedGroup 6 0x6041e6803d1096211c43c88a904ee09c436287c7291a1cbc9068dc3025e0c2c92c8cd89b873f1c6e194faa41b012c9069192a43b542c12580af03020f340668d811e3e4874a7dc3cd29f5542e1f583f919d521ee12580af079a2ee42ea87cd0f961b1413b887b10324ddc397948caa1317443a3550787a60604423887710160644a82c30904e147f603691fd2591540e4539258a9ff052ca7f8ff0813f027c0e1550185aa0dfca7fc3b51ffd027e04f8d4a8563092c1f582b1101607cc17991a8a69f08fc12287af01224d3aa7ec2fd1ffd027e5d2809f15e1531e16382ec813f31241c5809f29b9056629985310601027ea63803d07ca0624406840701a24b043ad8159013e32a41b38ce6813f1eec89e93ff013e31146548bf505ea0f5c05793951e3e212442394cb111622a49fb86a1266e523c66c94ed0f5d523e1f4925882b30564176409fa7fe0a7c1768bf5053e02bc78f809f07820bcca478ca884c72114424889d1116098aa7dc8451096227443c8304873f011c9a74305873e0c1413842b98cb20ae2a7cc20b05a553de3928fe6a9eb1eec3b287450fc20af42d183c105fe4fdc3d4864f0f5953063b28745059e0d6a1ccd4c116cd0ae602381ee856b0ae41cc82b4a9e71dac0b4855b250215eaa78c653052d53bea5e85a5183122ae45588f6a66f04bc99b54ed8e661c949fb54eb881e339aa74c64f0e91506e33e941a915722ac20754e78e661ebaa72c3cf0b7e04bc0ca54ada95a2d9a9d3c3f3274d475e30c874282b3100c8eb80d125820b1c3888e1502b20c02a71c05524bd4c06424888b06250d260aa85eb06924c040d6548f84960f549ca83f10f62523aa70c64f0e85537e8ac8316a84f008c00e9426a9bb00f463b54db8e6618daa6cc5a70b4215da49ac5c507ae24d483954d785320a540269276a9ab009400b80c8a9a70134025832aa7ef1bd49fb452d87ba14b43e754d19f4e3ccc07b8ee8a99f14847909455a8aa3452a66c01b0022032aa65c0270032031aa64c5f107f606b26fdc0451bf54f161fd93c4a97752ec693529388d24a4aa12c6270cfe509401654c7a80a20328ebc1890f76475c06854c585861d12a61c3e9081d53060708d26a7ff4ffc67354bf8c56188c3c054bd885e3312a5dc50d1a0152e699e87df0bf21a1c3c054b7839e073416a44f185b213c416a536b81da4daaa5ac06f1fc952ce32c86e4a963080c16b54af8eaa1f5a9c0c2f70e6a1c9c9c051958f7e4652a56cd2729570fcca0054158f7a5052a54c2d905a6084e3418212a88f0f7498b4c49a6f6339a469c5cf11a5307662494471839519e89e94a69d43519c75080f701fe3c82a53c5d9030e4c6ca3d86b901a152962ea87cd0daa51eaa51c14b28694ce699c9318a64710049914bd7865619741974bb997722f5c60e54a18f223e329f8c50927e1527e5f38c088a5b0cb432c852c927717b449d549d927a1f5aa4dc23f048e01cc40954999d6a042a5ebc2e505c62f5aa1bd43704ed525e2fd81b8a92b1d941ae45658bce45e48b284ff0b1a1592a46d48d19cd4cee1fc80e32675524e12186a51a012016402808a8673214c42b880b11020ce249ac84f12695246057945aa91f0604426548d98963532a32c67728c9522e284948981c6043aa43c753290b14a4584c5eb1611520e12982eb052952068808112a8ff442c58a547d80de01cc169531382ca4c4aa3dc7b9258203442fe867f288551e60bb823ca8ef1114956804f052551d6313862d0df141e682682af20f151ce1ec873b0dba1f220c9c0b10325365e2bd80731b2d51c61eb8e5099a30384668511787ae445a7b6cf6d067e3d32a37c5350eba1c9c35b546d8bf24cf2a35c3d9027e1352a34c2f706b124d649a87c4807b00f46734ea19d423c0c0828f7ea8cf3a8474a80fb1d99514e5aa9452a8cb19e43f35463908e41caa30c4910d5d517e29c85aea8bb2d9c0aa8d40a8b741cc880810aa8b30bdc3b2835aa8af1a94121543d8a724dbaa1cc1eb226d492e039924aa8670b641698683285701cc10954299e463b3c07b8f80a84711a43494979880a25e2a10d37b280b1d94960540381a21bbc15b4bf785ee2e9c88d87bd17ed1b3e09386cea7f703842f79212a6f74fec6a5452b8bfa101c29552f381a250ac37780d3056d1b4e3bb87e6807b1b4ca1485d926f600f2369c6d3285200f4a018c4b26f623e48d18bf515e234542d886c5015e4bcc9bb5403807a50a42ea937b87ba4c5c62546d3a8520f7436987312262468c3e58af11a2a1b142d883c901623944979c84b119e4c6469346d3989600f2367c0a903211836369860d0d9d3546a1e8af098971fc46a44bf785ee446c1fe87bf27010e4e1c9840e97531cdc0a38330954f0f649bd832a859302140be403d807a0b24a148d4d07ba1cc41c491a30f96164c2ea933d154e2bd68e987ae954f1cc41ee87cb0b264cf420286f50dee02b48d18a558dba1142524c2eb224525e637b86f5286520763b2874b0f9512e63778744859300f4164942905971cc497742c9807a50a439883dd05922bd462582cb17ee02bc8d187cb0d8a50e425c42cb94de29b439883891752468c8c586dd0dae0bec31b869b0f5d0b26a14803d234650140e141ed8e6a0794198403d807a2a9c164818707b604fca0182f706f64bcc195865d039620741fe911b0782) (ReplayFast.packedGroup 6 0x1eec0c4913d222a45b290ec023003a03ba8fec76322f505662e783f10bfa101c0c487bb01a24b04377874d11ee052c70a80d3056e09241e0815926de4f628fdc367081d45660739405189144e62178522a22b1b5ca3d4d29a91634a2802d0050aad3c7e33f87090dfa370e30d874299d30fc496b4c6d909620c4a458c6c990f078c36f829698bf1ddc8bd40e781ce353262bc3cf29ca456499b47138e2614dc18040e781ce2e92183c3e10dc2535c89840e781ce070a126c24d18be0c1c62b424d990e0c1c1264c8799d20da46434d5985fe0d6a18ac2f506293546175820107fa452255cc7ad23f61eba102cab90162319a073c09f01ce0f8440641e1880618a431786f9296d039ea468205013e2bc4073840303120bac129803d101a1ee446b8e69078244f46a78d5122720a4c63b8ca915d6211449b81e09aa3203473488d701ce00f463b8aeb1096233c6a84d4f8c6200ac18041e183c21b7436b83f508060bac1298d4f22920b4c3778d590df203a42f4867f023e15ec6a04d4f8406087410c86370e46353a6a8c1890806094c3dc83c11cd202a46a886c51b860c04706c023002a03226e1c7230f9616c469393191a29354673494830f92078495b80230191353e38887a681cf100c0c482eb04a608041c08ff12292039c40687b91cd20f0489e82fd1a9e0784a3a80e89a9f0a4c9e5823c99b314c42ab4caba9061f248b681e30e1a5422575c3cf29ca2baa2f4c5e9295d081610281c28f8b1b1438b87c4840b2e94a468c4519ce081404f880d07c239a401e8c7718f30b940944205840a3532559c3e11cd1081604f880d07c2235c7348ce702c20e04559876b0ab6277c2bd82050d4a02da559c03d18ee0f145788d151a6e35040c08e51109e2aca49fc3810ab6277c102893e95671ecc2f485292406349a536c1cb039a08fa4efc76b0f5927168e48ce691af17449c348ad8942142427f4613825e537a26cc1e101860a5a1a3c2fd06b9027e04f8bf4860f0d9c1b58c7884ef104c8fe424d86da32aa0e4d1092a05027e5d28af114da027c0e480cd015e2aca0e4c2df19ce00f463b812999520d9c6a8409f8386136404f8a6d015e09dc14f803d27fe0c1ca4692c10e9a339c65483e911ae0d94a0b925901a622b4418810f021652ec2348c77015e0f4c1f492591152211c0c88033114e223c17a8cd911ee04a41a381c9049a01740458821103e1f94380861303f5235e960874d007a31dc1f4836724b23c7c453888f11ee052c6e18e14860f4ffc0c485d5015e1ee401e8bb919ce0e2c18385fd01a24b0489086f70dea1d6c31b8025002e27144ef80c706ce3c7a183c38b195235341f493ff080602bc01e87b318ee0c1c46b836704923c7c6e18d9f05b21bbc6a744d9838609dc2018189013e175453680af0f723834a4685fd01a24b0416386f72862367c70a8781196e05cc384870f0f8e13642d784cb098a1254a5d8f329c1b09dc04f85d514da2ee470680d125821bdc37a875b08a138366a6838b05be02bc1e9803d18ee339c46b88a9108e06449bb81270e5e20d42ab910f0f521a6c298878491af0fbc46b4bb98baa2ee26e1d00b0366012c022817c91af235c6c0c3671951353e1f788a7115224dc42393570b021f5c65487551a8133ae6c087d695674ffca674a6d94da033405794550a423cca536c277013e29b455981c299a30e9c2784ab38baa02bc01e8dc318ee4ffc675837f031208043dc8ab319a246a42fe80d1258207441d2912127d933ae3e8948c873f08fc1cf824495672acc78f4cd199d60db46a74b4199a22d02705c72f0f5129b653681c29b031bbc16e4a6d84ee027c7058d8114da52326c0c0d1058e29be0b08e1494db50145378a6d070208046c04e0b84ee027c3e8948d1b870e04532820114c236060b091a9268a0e94561c76915e50c660e98318956708045598ff11586402a559c201076a09647ff80c702e62aca604c5c326310466094811884ef09dc0e14307815e06041834bb98db61cb43e346d388021b4a579c5d50f9a1f2c36a86db24a10c1ea8388a924b253ec1834317825e1c7418b4ad18cf618da13bc27717e92b0e0488ab3809a08f241ac72f0f5d0ac639787c684ef2ee401e82ed04ee20d455c8ab315a2092c1f58ac324b20ac4453941710fa034ca014ac386da0d9c579940515850ac656883eb049600f455c83cd1c16383492c88a7115221f444e82f515860584a1a82b0906b00f463b883518892e3e207887b86da0d9c6239405181120d643d8d8107d60fc441a8b8e9b030d9412583d31772336445494ea99b302bc42395070b0e4d5a43dc27705da2ee443d4891802203ba183c0af07a606049ab81910b0e0c1a43dc87b07d6339a43dd2c10e9a0344377824b015e0f4c0c0887b26ae06442c3950710fe224445482b701a638540a58161060e103c88a8c8690f7092c2038845109621f443c92f304e2370c18583091c1a227213bc03d18ee2ee404f827715e23114a85824b015e0d9443d93570b0e541c4549259171e0e2ca46487baa16092c0c08365079a211442388a924b22e3c67587b3113a0bd441ac37f190d09de5788c45015e06041768bb90496542c90e85d510f620d413b8d8129f63c7a41ad50b049602bc0c083cd26ae06442c3950711523364183c30b060e20d41384cd9aa1649646734277815e))))) (q (q (q (ReplayFast.packedGroup 6 0x6940bb9367048a1b5c24b8ff689ab05648fd8b5509aa1d2c654838b183a3de47c2833d067e3dac7a7807d187a204a3a5c15923f60e04078915509bf148ca5d8f7e89ab47ec08587650ec632a401e874d09a9067680781f10cb2137a0acc19d021610143a587df058e0b0c0ac91fb19520e641c591550a4652ec189474b8216067420282db02b247ec3a6828689ab51748e443139f5a29947c5411f823e0f020cec313164206741c5809f05da4c6c36b91990f59067660e8313071600f41768159013e042c65487ad04721a843a585f909aa1ea413c817d22f606743a4474b862630743a5419d830e06746dc87a8983b47ec0784b2182160c4c3ee87df0bf237a43a5d1fb16aa0e2c17681590f0e32a46a084d50e963d447af833d1e9a088c110821710723d6c74e8f4b1bca3d5226ad1fb16aa0e2c04f83df02de13543d68d3728aa14841118fad14cb0cf47b9431385da056404f810b0eb61d84189838b07be3534977931b0dae07b424b879d050a05dc7fb82428627042c3b1815923f632a46a083130e9705545b3431382b232a43a6803d1a9507b61ef85d906264c6a0acc10b0eca1d141c081ed08020b0c0ac81d1074a2994a7a41ed813e0bb41ef91fb02162d543a293c90eca1d2c1c08be7007a30740d284d501520a0c69b94550a42043c8228f47188a20b418591091a462c820d0c38703d9039e9fb81a101cd488e20381870f760f8ca3351fb8376027a8e4cca91a97339c6a583cb2391474e90e8c46823f0d4c08f51c999ce31dc455c3e9115545660228fee9123004c448513983de3f36009801101d93d8e7c993d89cd34484a0485ae850f0a1c6734d8181e234da6a6c6dd0e5a1f2269bcb550a4251547c54d2981d24f6268bc23f047a02543534d0187164d3a655c30d06163f3264fc1890f7644f4a524c99a95a32a208fc11f188d0b7616e8ce6988f1c441804c2f85ea0d261f983488bdb17b40718c4683330f3c2df8198962b056ca7e4ac387be135248ec91d03fd17a61fa85e894c3037c909493f87f22c5243ac5fb22f5042e0858ba4873f0bd4309410b82165232189c28b03490b7663b836d1a91042e6a68ce7007a042c496809f101a042c43a8ce706264bbc391872d07c6235c98d8ca91a6e0b749ff8ab304a61b5ca3b8d1508a21a6c101838b048a0254680852519310b7601e8c77078a0fbc16e840e86270bac1f78ca917ea496416ec8a7221206eca56427587be031426a8293024e074c189410b90ea027c40692ef0e461cb41fe81870f720f8c89e931b070200f45328ac30216327c1fe8201070230bc1cf931123a60b52085cd150d8a0ff4100838105be0bac5fa86e701661ae412d82dd01a606ec5b393c510a6215c43b883104ea043c08581d30a260214a49487599ce00f443a892d013e339c8e483ef007a24fc63b492d9b0231da43acce7013e203449692ef0e461cb498d838114ca29846228875193f1b5c2289373187921d6530931b0d8a4bbc39683e307de00f46178bf515e63454059934910ea442458a81bb16cd24fe0dd83c5188a2d9ca3f840e925b4c6c97783e30bb21ee41c0818705da0a1413f828b034a05dc0b78c1d127e488c4964c1d870205bc60e87ac85430a841a24c998a26108c84d4c798d0a3d8a636c85318cf092c1e6880a988f1bc44564c418c321964a4d4ac387160f8c5798ac3187b1a6c3d64c2f87021a6c1038245047e011c0f84c1d84460d7a04fcba5013e070a600d44b28012e3e1f0939c94d7500452ac367281d0a26012801f26d504a6175840504a608047f88d510eca0e040ac835f03a201dc9e88128850f507c01e8c7716ce349c6a08ca928020bd41b38155260504a6175840504a608047f8838102b20d7c1d282ff00ee4fdc7f280e783c60a4a04fc03d013e039c0948289050e034437a92c103124b9420282530f7631241f083c10e22295465542878f7610140c48b8f01a21bd496092e504a650143ad828714d618da5c7d13d07c2299a535ca6b1a9e2bc61f083c08513039c96080d102520a2404f428785d60a1a144ca6114ca0a22575c20106fe46a2144c7c10dea0bac6248e21050f078c350838b047e091c16781731c2904a60948ba482b30e041ad41298386537404f80e702b204a467383e1239250849bd838b19520d9c83b4129807a31dc16f8af1050e04a4673428782b2027c144828705be039c1d183e1078600f46738aeb26f52bc604f815907c24562575c5fd0fc21d3421394050eb60e2ca0c93d90c36129443d87492716148c2718443002600440778e15029632a4455c367115521ee2e784e722721392102c65b0e8d056657881c319ce0f24073809f007a056443d8c01040a319c1728c6c90f70f2460e8aeb285e212442388e5115230bc2e1887b079244545c785d1188e30f4097871d0c26447c17a949f18812bae17283eb183a0f2488a85d115d6212c42388311152103c1b38c79193202c4a458c9e98f30f241f582e5108e22a4207836d109620c4a028d17016234a260ec3c918f250bc42388a9183a2e3ea02941923922e3a63cd42118f10566a6e8c4501ce339c734803d05ca50641e48ca923f6229c454887d111e211ca7281591a6d39a667380e7013e5014734937a8c270f3c30952d781a629ba95bc65b23d5184e30994e4a4a3009400f80ea98db31b47285115880e) (ReplayFast.packedGroup 6 0x50d6951851b255950c633a81852222019a27ac06d09e950be1348f5285d310341744f1784d23c5aa14c073008e086c04b54178cb64ffa963c63f08da405a18dc31b258d4d463358692a62f1e7480344f58cd613d20f6c3ed078a0bd420781ed114d0fe62f883f917061bc442c949c92f31eec4bc52d98d5e02d433c86aaa3b70f742e59316922f00dc3348916a2330f6488c8f930df926261db83b106b1261e4c4898b06ce261a856c49123b53e7633a8f9c9f9f41148568dc586223f3a05ac6a10d3e02d45cc4b7b8fda341a05ac79d0c9a194434f86a1016a50a4a068dc50f3a1e843298b7b0662049c34f864d0ca21a8405a94290e9a2e44a0b940908de4d4454f87ed175e445c3b18845173a2e8c8b285e725b1505e3ce87a10ca6513c5bd4dc58ca61a845bd8ba917412dee3508b7b0f3a1a7c32686510d4202d4a148b91282e2e141b3879d0f42193434f86510d4202d46e29428a82f1d943f68bae9b8b505c85940b5a636468c1588d4d0f922ee45cc8a9f16f62e845b98b9b025e02d42118fd31b8a3cb2a16c7f318fd50a63508baca843049c2ac541f8be64bc28e3d2cb238d50662e78552a82f1f0c85b540da1961f0c86354099de61f0c77b540391b2180a8c1c5c9230618229ffc5c7221d30ce1ec81df186547869b886e30f7e47829f6d117232e06b29e8c73123f54efe20287dea75319ec22f528f8daa4a3a9cec5ff23e14e1e1e78194a70b0f8ca53537b86fa51620c9c5c303254dde1c5938a98971fcc6254d4d87c23532685c3f31a152c561bf8b14a6d7096c9df534f8776016c36283a905314d2601a90449c0b220c702515fa96e457a94ec3d325394cde3279438a63b3b7423b8ef0a62b0f4c0cb51cb82d2472a5d4c3891751352609c8d489f0b19447c253058cb61112981c0df28894bce75080fd01f2040474b4e938212041c74952cb80360044063526b8d1218da91dd23b210d4866a148d01a4323aa40818f088d871374680425d84ba1b0a4e2c9c524760424754523b938a3e9a7adcf551dba3d6c778521981f203f474c51fb87ba1f3a5dec2e505ce2ef28e4c3ad07460cb2011c023002a032a8ccc5d90f9d423e299816c9ffb11ec85f4ff78b7224a27d6c29126a13e1602784429ed70f240cb4f559eaa431423790d69eb711b47724f5588ea11ec85d4f4f8b6a16cc6604d498a6e35227a6c16928d13d2e327865306593d1e328844299bb16dc2d98cdc9cc3402485c834320b538e61ee93630f9d0be617c83b905f6517a6c0c1cb039a090a69bc1cb1a6d353e17b840106b1352e32c92ca9a930be49354d418c324e12672cc8d274e339269bc1cd0479349e86790e108ea3ba2691c6570879340632b940c955b0f241e383cb1559339e03a8047012d332e42881ac993f011c26d4c998f760bdc91d4c47a82245ca622c65b0e81307603b807928d12d9e0588aa296ab16dc2da8cca96830f6c0c3913d285a0f024e2c0fd02023ba2496c07700de05f23ecc1df27511e9e791826f206d1dd6829833b20011c3633790208c27177c2b044df9f1a3b5407b8f28873353948cb93a6868b0074008814883db0fdc0c181ec85e71c94a6d42dd880e327a158c5d10561098e0c0812f04c6539208fc189023e06e2154d2ef262a4c6a13fc6550dcd09d62e884c10f950936097930129c9082e38e861283db4424447889d03520aa41a241298e9a1bbc3ee409f813e2e92085c16504160d7a073c64d0caa1e9a04fc03d02161eec09489c5080a027c0c393ff07be094c1e082f323f62d9c0f682df18ee039c3f087df0bba1bbc6738c991a4e24b41e2885310ae0384444881704ea22b468a40e78f762714202818727fe0f7c12983c11a9e0b7c1448711188e048c26691630fb2039a0f6c10b0f76100404f818702520b7c9ff83df138a094c1e082ff1aa21bd47f892e523f607b40f1845083db4c747f28292825300f409481ed23f630720f6c03d013e04a462492ef2636195408587bb0802061c1f1913d0bb207b48fd837f049a080413f81b7268a48646ac93f702ca4f447f8427f86fe19543ba876f1a2e1d1c18f8e60849b47ec09481ed06fe0b74a2941ed807a027c26f92ef263619541f18129030e042c3dd839903da10143ef86b9057a1bdc1e0870d08a107b604f92ef263619541f191fb030e042c3dd82ed156607b413f8b4102f21d1c38683c1080209346c04399825247ec1cc837f18390e668fd839923f604a4085809f09be4bbc98d86550e121d1c5a082ed07c6061c2ec8141034a352418f8b55183b339ca0f824d18ee0f14207910b19312d5620287bb0eea08045aa82390d4e05f41a9919524921b9c20f94bc96ab090c0468fe502b12d060a081ec965f1bdc3c04b218cba1d0a532c5d32609137e0948c48892f429c3cb90e6850f3e343cb8fb482b33ff47c64129892e0a1c0ac81290e960e2c8aa91fb09be148ca5d8b2f168241d41b394dc8e970e0410092191fe104a601e810b092e101414387df02b247ec167838b025238e435285232976423c83a9051067a32a2094c38b080a1f7c1678289025253041af82ff02ca340407686a1004e4fda26ac65903e10a1e08587650e9a125c20282db23f60a1a24bc4d5007a042c04f815925de4c6c24b8e3923f603c40ac86a516aa137a24bc7230e5a17641f187650ec21e7c3ce949b063e)) (q (ReplayFast.packedGroup 6 0x9140fd8e270f7218ec31e8d931d1a0a0c26e8d4083f738c4118868d048a0e6c1558dff08ea01842238e270cc6033c3dd891f03fa4d4419b89110e0223040fd84551f72038c2ae84e90f5e1dfa274c68b1b2a36fc03b84e8903f37fc23a80611c4e198c3dd89330f0e1e4c6e48e830066022c40f87011182463c22a8337237524ce49980331b9124ce23a80612552022a431c475088e389c331865f00aa1a3411887bd0f72111495187410e92126c3c381df06521344267886313de24cc14f82ec93df380c49dc63b1255218e01880331af51a4e02a88628737197c20c82310d1a38c43df85ab077e16841d985990772072c3498d611ace31e41ad8d750f260cf471386811ae6168432f81cb083216643df85ab077e31e46ba87bb07351a4e34982310d1a24ec12246939c62396c71385a10cbe072c20c85990f7e16ac1df8c790c76198c7418dff0f26454c8d046678f7651d207ac915104a0ab2067ce3101ea033c1178e76819f03d40678dff0f26199c15591a10e022444349893b9cf60a163df87b90509128e3df87bb166d0dce72d8e451cfa1a0471342ab846235b2142c2852965033e07a822f07720ecc1ac8231019e35b46ff82ab0d0a3a0a156c47b23e50aae02f841b0f7e1ef43dd81cb1c4e18dc31c865d055639dc1b982ad0f090dce6f18e910f32128a156c05f0f7a16843dd85a70af21df43c384a31bb90aae73b847b1c89033e07a822f07720ecc1ac8231019e389c4648eb30f7a1eec1b982ab1ade35846ba8d6506761df431f878703f90aae1b982ad05550dce3de87bb1bbe378c6eb8dd328b21e143be855d0f0e11548be92c6855b0cec15688fb23823972156c7bd0f7621bc4388841104a45a4045855d006e1e1472742ab8f7a1eec7008df91c1237d43be863f006e1e1c49540cf9bfe198c1188eb301ea08bc067867f1d1235d46f18e6708ea47044388701104a2444961808b245a36540198e9105064d9c6e540cf84623acc07a822f07720ecc1ac87bb0d160aac19d8d5f1bbe375c6f08475019e3664a6c877f055a244448a88c1104a47342758dd906e6374c02a92c31afa027414184d101950dce23a8916855716842d385770cc647b4380891110de1d6430c822f04621efc3dc87bb0efe1e1c72d82ab053e0bac3728373127635bc6b886938c761a3a1b9c66304620dcc6b7917f1ae10dce30c866312661a4c1b949d38f861832155c7bb0efe198c8f68701122221bc3ac822f05be08c415582ac927708c423a83731c8e0c0c8074693860600bc0f842ad8f0e357c6ef8de108ea200a155c7bb0efe0aac2349145181611a43c387bb19621bc43058e8685571eec3bf87870f72302c1558d731d0e11d41ba8c930fda3252155c7bb055e0aac1568cb11276328207ac3b907660d6411883bd0b421ee43dd85a703960914329869313a61a6c33b867b05aa15fc07a8e371c1238946f18e8f06760a946068c0f0fd2304207ac3b307720d644f780f5077a0ecc16a87bb1c2e37e4731833d054a288a07ac3bd07660b5450d8dcd067e03d250dc7bb067a286c6f08a23054a373a511cc0d180e1d3c6084a1b867a03d24f7c3bd07660b541dc83591c1e37cc6e88e291c6a0d0c2af8e4a93bb0cf43dc87bb0f22322c65987ed1969274e0e583b907660d6411882450ca61a4c3df87bd1c4e18dc20d83b907660d6446489d30d4a38c46ff841b0b42169c2bf8ddd0f760cec4f789dd13d21d3c74149d38b42169c20d857f07720ecc1ac87bb13a6286c51187551c6e382419d8de2919335b472d846f1c891a4e3df87bd0b421eec33c878526ea18da118c21b045a08c43498469119205cc71992cd07720ecc1ac83bd0f7a16843dd85a728b215dc381877f0f0a1e1c33f82d51c6237c470b8df91bae398c19d9095854a302a6f8c4711bfe50e46f8806d11f6373c2be8de09d171e1c3474e3391921a4c118821b1d1651643818e331cb53a2e0b9869308d216842d393b29c970a946034e3388e237fc7188e83287201b43c98fc31be318ec8a947039cb611b47224693846a086c11682311be2387c34987011c66380438181731bbd1c0e3df87bb00d249e419d857d0cc607dc3818e869be31a4c3808231045a086c3df87bb1be205cc725866b1bba01a493c915703f615f471a8e37053e5152725c21b1bfd37c66f887011c1e47040b98dce8d2708b470e8235043608c448886931ced389e3df87bd0396106432f8636919308d473b4703853e1c0a349c7bf0b560efc2d085990396232420d86930cbe31e471889398c161e4c74146938f7e1eec3498e2723ca2cdc71a469388361efc2d587bd077e16842cc81cb127231e431b86630d021a4c7258e4f0f26200a349c63f23ca1a4c3c98e8e9c0f3a2c8f28e489273196432e89390cd642547034939a35a48b474648c98f7e1eec464944b28b2514c14f945d1272452ca274939927245c471d49398f7a1eec03692c910e2231c7ce855d22e2182c49c878725d6393aa2ed45922e2389aa2cc6690cd637e2a2ac67f0df5514e3dd86fea89f37e46fa8e090f264b1aa25c7bf0f7a072c20c865f0c6e19fca258df31c121e4c305544b9cb601b471889391d05232672d88c91cf951163cd92c6919319a440191e50d2218ec464879b1c4d23266ff88c9287339ec9c48e6c9c8f3974723846f1add393631f863d1c99) (q (ReplayFast.packedGroup 6 0x11bc84246178c2e11a4291863c8cc717543e546178832106c46486170c7a182e20e841f0c1518f620d84190c7a3b74772846b1dd118f620d84190c7a11cc23c90ba8c7b106c20c90bf08de433a30bc41b08324e6a305c6070c0a16ba2d5c2f707b24c3a2ccc37b1e99154e07093c489d302c496a439b88361064352809509310dce3dd85f522410d5e29e842c864342642af9000863f186431186e6855734dc4c542918aaa4bfc2ab42858f322df213bc799251508c62fa8522843b34f410ccd3b0fda336a104d2b10aa5013602687bb175e1ee40268bad0fda2e420f8c48719cd04c64cb81311755079e3788bae82631a6431b40f58f7e1ee437140cf838e09da02ec1c70e0a0d0c30b887303fd0136067804d08d223b41428e5a809b03d414280cf042e0aac10e8e5d043238a410482310f7a1ee40f3804d26a604c43058913122a45ac412866700ba14ec6eb874902de399429e8dc682631ef43dc87870f322c84732404d81ea0a1415580cf042e385c0818d89009a03f46d78209043a397431f803703e2402c7fd8303031e066c2568dc7085222ec45f9175104e04c400382ac83cf03d414282ab019e085c70b81031b12013407e8daf0412087472e863f043238a401b865d03c639947fd8799095a4a8430540f584120aac0678219042e08741dc85a70396106c04082910cba078c0f3832101ea387c08180fd1b1e0d5c6db40f5883603d408180fd06e60c7c71843738772169c6c98dbd06af402c04e819b248d017602e82ac81eb383c7118dcf0f32017407a860a86430c8470f810301fa363c8da8db68643387408180fd06420c7c6c191b51b4d0c866c991b51b790c7e01b87990c16244c8b58d9b095a36347fd8db4841308241558285019e085c0e58e3b1c26020414881e303ce106c1dc85a7020603f46c28dab201602740cd802d236e0492104c31f05560a140678219042e08742d083b90b4e072c32f8e270522080c10382090d0e38a472e8e171ca6399c3c985750c16245441292c301fa36246d784d122c20274502812516790c7e067821d04620c7c3448e270a0a1a2404091f6863f0aac14280cf042e042470b42918f7e1ef420d926a850b08c46b68285019e087473b4285819e11d41428e270d0e0a4449c80cf050a389c34384751222230448a882500c2022c019831f02de372218fcddd0ce23a0a148c0cf043238c2142ce4508ea018448b42338f7a1eec34383570f09033e0678dfe83f711b491540cf85560a14067839b10d645ac119881f050a0e6c3808911064211d4067822b04660dcc9a181030f7e1ee472681fb151e364c1488e8c83f70a141cd870112220c8423a90170f0e017c067822b04660dcc492934310e2040c4638f9d0aba1eec0fd84e90efe19fc1bc8e07063e3642274c7bf0f7243e46ca8291852252ca0fdc7bf0f761be40fd8e8e86e711d4709866309d108ce142832108ea0e6c3808911019e08ac1b9823309d3478c7114233819e0a141cd88710e022444190847506e6231c7ce855d02064d0c2d585a10b32169c37582331cf60c7c6c542338f0e389c2238285019e08cc3dd837903be13a43bf863d0f161a2c93f90f9233e39ca375c285123e405a1b9c7bd0f720c8c590878712410c861cd8701122221c441282850cd6033c11587bd0f720c8443184210dd60c8c59087871cda0dcc23e88028dd7197c20c81cb0dd6247e31e8e8086430c84431c05f055a391240fc7bd0f720c8c32e87490a763914333c63f08f64672190c5050f7a1ee4190863b0cce0c8c59087870c1611a49f38e7a864319ac3de87b906420c8c7458b2086430c849f48e5a86430c84234847f2686397a190c65f077a0eac2cc85a7254624142ab829906411d463f88c1e8dd71bac23e86908dd71efc2d583bf0b4216647298e7118f239cc3c5868e8ccf18ec31e8e8d1ce24fa47324663806e18fc3de87b9064619743a48b210a761e1c215915126a10e6e067822b07363872274c65f0f7e1ee419181df1d1a364c26e86ea87370a1402f857d1cfa370414f945286430c848074285819e08cc73b41fb8f7a1eec3bd877d0aba0cdc40f40cf83f639dc71880cf0d3619e41dc83b306b63a0c4ee8dfe819f072c32981fd045e13a471880cf04621efc3de8e270c6e0a1471d803711921ef43dd839b10c6198c70b439b9bf2399c8d08871104a46ca142c39b08de247c333892b0f760a14540875114e90a161dc83b306b60a12333c3bd07663894704866705aa26ec747491f873611bc48f892b8d4a288248fc7bd0f76218e3bd81690ef9207e8958f9c87371ef43dd8df50cea0e6c727881f0ef61df42ae83371192463c8c29390903f384c35288c913e10e6e1cd8df489d307ec7188231039635bc1178653103e389c274481f9ac2358c1de83b3077219e433b835b1aea0b546b9833d212913a60fe8d671ac21efc3de863709d235d4464867500da1ef43dd881f0ef648a43be481f9ac6198e35289f089d335841cdc3b307721d3419e835b13c90a163c889e883fb1efc3de841b15a107ee15581fb1c8a0a1423d863f03fa209448a93511bfd07f60fe8dfe850b1e6c71841fd80be0ab20fdc2310d1a0914718839b055607f40fd87991d0107ee71882310d1a09141cd82ab03fa07ec274863b0c7a0a1474644e9806224aa0fec81f0aa2218a0fdc2310d1a) (ReplayFast.packedGroup 6 0x17cc6588ca70f6635ca6bdcca10a0e060c25085bb0bba35ec65885f9194e14a430188ff221222841ce94009af7328428385bb0bba218c2a94d758fe632226b9c529113e214c2a94d6f8fe232c26b3c5cb0be61824158872f27fe4b8c978805327d5359633381949ac30f743e5482787c227845598c9b1abe32a43fd8cad11ae353416d8ca5104e329c36b85290f924c6c8d18717158a19c462c4d5f8bea172c3f08c95084d209e3dd89e1055a0b6c5178723194e1f843ef85eb0bea1bbc5688ca11952209c60546718b7e04bc3384d41a546139a02fc03500be4f548f64d2997222ebc3f68bac999719e4388863694730cfc19d90569387400c19e8fec92df275c51b8a3912de254c1cc89c2996b024c047802c855b1f2c2c9859b0fc244f451741d98c7e017c15681d926a12e965d28b910ff22eb264cc3e1171e35348b686d70c6d325633f916d0d722022649c76524d131e633b91ee983b01ec4154c118d721a0431b4c0f9b7215343a445db8eca176a606c5f3242d2fde2f28ccb0c052df63c08c990ef52de602786c3088a196c3e74b778d7602842554019803238e25a0c0191a512cf600c8b4084eb006413a42f380320bca0afc01902bd2bce00c8af2966f00649c04ad180324fda547c01929d903a600c80e892f300644bc4a818032492253dc019262129d600c8bf694c300649fa4a418032457a517c0191c41288e00c8f88944300649b94a1b8032459a506c01926c5281600c92fc93e300647e444c180321302404c019101118de00c8636805b006401643778f360dda4f7c4af0c4612aa276c5f90ec61f72275c4eb1f6613b486d44eb89d613bc7cd41f1845a07c2010c047004127a6024843e93cb19ac81049dd85d6025a4ddc67d045250aa4d5cb7716f20dac5be49978c321dea4bfc01907fa094c17b911b089e06349a794d3005a3074a7c495b876a0e9c195491780aa496c937925e896b02d435544b3896612d479984b11e5912d625a84b7217d12ce8718f390966431a1cdc37b24e9006600c839b122d24e62fa87dc926710042134921877a2482495c3ab077a013414949258bc2180a490c04d0529247e89481ae922f28343fd8a748e07500ca72439b8e060e6c4cb491182aa521220ec3830839232630188c1919e240a45dc3e122d921ce20382da90c72144301482797061284072850725d9200e1fb8a608f17013493046e387fe058494646a98b7e1c7488f4671a9ca199e97c85428c6b0b84318c24b0c5b03949924627a32e539230fd00b1e55185e1f181a48c171e043f0441f8baa511a20ec2f7080252521a4c2f506d21d4c1a4441b8ba2155220cd18923150dce1c381df0661006600c809e826322b48bc884481eb1cdc9cc402b88024dea013c84f2405008611a81ee80330dcc00c85cb0f72107420f80f4803300ac381851b145e29041b987b90042006401380ed12fe038430581871fd635dc058895a805700ac51086170c3e106c20c84950c4e025435487870c6a18b430f863102610dce33383730f7600ac0108019004e2884520895b0ce2146c3058a2f019206248a780b1275e25fa338c37312b617d400c80270c12172451780c9016214247994373830e17341b9466794f62a043f68a0c8c2f106420d8703093205ec381862d0c3e106420d84930a361e2c401860b0f721b8c3038373009a0ef41d583b90c62009c73d8a7b0cce0a6c8d5861706561d243d7867114e9200e0c3895a8f17106420d87030926146c24c8027031e4f2c30386050f1602c4517478b883a107c6c5470380562882375c5f30ae91a2e2e5921a81eb062407a46718fd22a02333ca2f0d8e26aa190c321210919162f985768c2f106420f923089a71914a1742258b9603be2f9860880b70cec0b9900c80571064112802b0d16185c333823b00b608e4381867080b7427423590a680570894345861708d2106402d80ef046a08a411d86eb0f1642747178e3120b642cc81e857109a601b442e8f8d0e0215f4015478b8dd61c0e2068a0c805700ac85a46eb8d16185c077823b045208e4112907720a61bac42e8701231e05cc3ba46eb88321a2c30b80ef0472420411a90370086016c8498643047641dc30f863100ce114c01d929103b609847e58f23212e0c0ca65931b02821d222b8c26900cd134e134943081eb17dc2d740ef883211a407a841b27621baa02dc68b08d21b1402d84d309ae03ba269c41d0f16134c20f868b0d8a016c30b8703100615c42d748118abe3c4a2b8c4690ae1200e316861f0f720eac1de804d1cee1b9411c82928e071a2c362805b08d2106c20c87030dd51e2e34586c500b611a407740f5883610643818e7681df187c07a80ee80b7185c20d8419276208e402d42258c2e106c345878b20c208948508221210a086c820822921ae10343cd837710051e2e20d86170f1605ec850478b88361e2c820868b0c2e209c20d9041083242ec206817302ee404c7ea833b08a60c2c408836e904f421411c90d702e605dc8098fd52382207e888889481df182c292402b8c6a18b4313861f0056008400c8631004e148c28f80ef01da1be42e482cd2771200e0bb8fd48f1711a430b841b083242ec345823521ae11dc8678e5b1cae1bae30585228d17185c23480210032025a338d08708d64202333c667217e11b4870466788e211ac862463da102)))) (q (q (ReplayFast.packedGroup 6 0x4a61f683d1128a324c0948a6b147925c6314801f1365259e202828892a70bd462b41ed85ca07b24a3c4050df925163f68a7c86b7171c30440ed838203b2108c51b0c1103b60df80ed12f5072600b8025018e2acca6a40ed803e00940df80ed13920d6c4ba894507da0f1400b89671566031c108897112a6251c0e494008423007c01281bf01da0fb431786290c42073400b81cf0c66074446b82b10422382c1d1816f06b2359c3c285f5084e1bf451182df081e229c8849401147925c600b8029029225c40708a37133e04bc0578f0c92e33c147a180af025e268a4b3c01f004a06fc07689c906b625d44a28017019228ac4b38dc11f19259e1f683c512e2259c6009259133d25d61c5899292e30fb445388a92212211ca0082bf1449259e1f683c5039e072c98483e105261cbc16f840f114e22a488488472802539451b4945837e25141c5898a928b252c00b801f004a03b44fb80e1128a2acc06489f301623c124a2c94b002e0094063899d015e3c124a1d04b20810d6e1b289c90b9607344a2894306b60e8c46b87cb12e21c5c4b4836712ce156c4ba896f8a5219c24a4c09528ad0d6e4a4836512d20d9c4b3896303a207341ad835902e607340e58243136e1e7498449499926259c1b38968928b27244a28c931b9925161b2896f13921ee400b8029039600944a2930915660f8439780c9227a052450483671ba225244c780b112ad263e0e681d113aa28d41ac8983829653224a4cd79061635fa4a2c1cd039e25144c185f107f625244a5899d139e0f3c057898f108a442449b94c9278a24fc19f80d319d626ba4a4c983078a0d9c4cd8949015e263c42291090aa6275a4c7c365002e276c0c881270421260e50b836713d9251600b8365039a07441ac835b02de05cc10889b7002e0094063836505e229144a2898b130636f44c782e7025e3c2a522c5cb0c5e18a4310801f004a1aac91f87c701da1b9c28d8daa936f007c01280ed0c5e18a40e681cf1a6e4f6c176496f9392373c2e58dd30c121a2c2ee89c90b960e8c3e588d707ce0d940e68dd1136e06b40d7884f0296264c525896f07fa0d7c4ab879d0b7e29b41768ab3148a294c51584a114792916a008a4492df03844b74dd38746235c31980291b9e14e42e5916d07621ee431780250c0a16bc26284aa94a7060c3d985f10b2214a452c49b793b6324c1fe895729ca294c49f89b69ba3214c4238a4b29ca255a6e7c3a311ae0d940e6855b13b621148848dce93b737441b3894929ca276a6e8c94b29ca27ea6e7c1cd06ca156c1f38dcf06ce50044fb4dcfa802275a2adc1690ab5373609483671411372e397910e8423172c158872f0ab21ebc2ab8211244925160e681cb048625126e4c5f923f9371e0c387b907c644f2533c7f30fda299a6e0c95301c2250a6dfc3a306b136f64c180af12892a0e5418a130fea283a541c7f90ff62a0a617c367185d36de53081b69b6b1dcc6ba439f86ce0e7a39ec73d24d936be1008ae29b573a849798e931d4e040c7834aaf816602c45574a2385b2288c1694da7803600440644d9981ea22f45d44d7d8b8e10bc41485a50aa9350617b837b065d32a63d885bd113d329664487f90fee32a40948cac826304c4728487f8bce143422485008253209c5628c89079221fc65385f5166217ac1f68d7d10a6215c42a91090252211c40b8815114e329415f85c719361824282851b194232440709449089216142c68501032a1bbc093933d0fba302c3a682e50ace103c909814b06ca0b22094c87f194e14a44138ac50bd617d4429885710aa211c40b8815057e326c2e486091942141428d80e1192211242b081290a0121fe2fa876325820b6c20283e707620e8c6ba8d990f521eb433b86fd10fe171c90a487f904e2b1465285bf0cee193c6448b310792302c65093ad0dfa2e0c600887f0c561afc4298c9b108e17243e68197032a18243a480a9024e146c6a08aa69b33302c59880df19120b944138ac507120e2c0bc817518b20bbc8bd80f1194a04bc7a04d9593c232645068d95195935ce12d928e904f328441381c1195232243fd87f9195a32bc1f188d7194a16cc2878d72904f07046548c890152366459883ed104e32846cdd4010a1e5142413cd99166207046548c890fe61fe46588caf05ca0b9c6058bcd080a209a6ccc1c1195232244f087f30ff232c49c28cae9b2b0db462c4d938ec21bdc9df4d918942142441888cf102e043425d84fb010a10849c74d8f829606a26c6c64f22e520ce419811091071dcc3b6863690ff32241728bcd04962cc406f83eb078e2b14057887f038632845c1933b10a6215c658884710624e540878caf0a0a1a2a43fc87f1106211c42c81970b0206ba6c4c5e526053616057943726b935f6a008ca09ae735f45e687f3196227843fc8caf270a2cc42f283e30ff632b446b8ca525de1c8c98d86550e2e17643dc8187034a049c6b98c9b15e61d846c18ca71aea1bbc37b86351815360e294860323ea150a6b9cca5095a35cc37386b90d761f742d78763254d35f63f98cb113c21fe4657938516620f8c3fd8cad11ae329498d92ef0caa1b5c4138ab3145e101464d8c0b094203946b98e3c9af71cdc9c54d758bf21f7213fc5d926364bbc64c827e9ae735cc59885f70bfa32a46ba8cb09ae7328425085bb0bba060c6bd8ca90bea) (ReplayFast.packedGroup 6 0x3b41ec89a30c16049c0b78a3d038204a2525c0eb148b027c53b87f914110c4e07583128e1b1c345044a3d838200a251cc40308a128de0f19482946b174c0e14a2b848a011c11f478b80e6011c32e878a944b04540318800942f0bf499a4649822a1922509c67718c50bfe3af82ff06b91b3e2cf859d18321b3ca5e4a0f816a539a501c5d113f527fe1f1919893f7193c32687c693ef045419f815693e719dc9eb49e18bf227820d1c1a324190ede1be83b6930b143c4c2496987e625a2354c12f0d510d5e020835693db18ec8de49e182d2317a4edc04d1ab503be2e380ee83a30744665455b8706156a4ebc5d11b95273e2e392e2939308e4a3049c38c9e4c5a37dc3af0df526fe02692629373209c56244cb89962dda010c653004124861d58920936f1b649f749a7890e482a4ccc04d1bd9098e1e9826286730fc419c434187e20d024c8c7b92885263e4578e04931b1a1ca1249878bce51321c8c3911c2125ee20294b8876f0ff459b42f9876e0be2455c3c5115525d63268c40860b0e4418249638bce51221eac3d526c9255e1be8a7491ef193499b47758706277a38ac3e122291bee1de8a7a8c6717e40438d73110518be2fc88830fc118a617f87148c431cbc1f18141168e4e342ac91af05c1149617189b288a31ee45784313931e2822155c62f0c5218843198a7714121fe4386845104830e1c07641c987da29549d341b5816226ca0cfc50f291103ae4df819f07c207243058ab3036a101404f89b701d602a4504897b13720b944d940eb833e2acc1f0860b039206d40e1809f136e4bbc20280eb0c42073c31981cb05260b84177817702f2050409f8d810e8e1a943ce8525039a0aac4ba8312836b067c1f0860b0392371c0e1419f8392005c01282410152031c0cf8dc707ce1bec3ba81e1137e182c0da477585da005c0128241018e371c0e484050eea027a0dac99112c6366c4c640eb803e00940da80ea84830724120809e911f05e42aa42418482143c51e4241934e223c47b82410806371c4ab48f7848218bc31486fd01a21dd2447ca09048207249dd87f3111e18bc31482ed0dfa07840688998911f0b9c9ae8845111e3fdc06987b9039a073c0e8840305a644f41ee82f115d61dd44e492c11c2a1d340a588f713c1261617180e31fed09060e481c305c204fc0b7817902ee371c04f86fb1386078412082ab8eea10044134241839a0cdc4cf8775080a1f6c155898724a209044c249c38392027c6e382ed080a1dd24bac97512f526fe4df87758eea28224dfc1c9013d25962f28cde85130f3c728424185ca41e47bc41c9838228241208289278e273c4df85f504824cf414482c7080a255c1e481c913861ee40df8a7112f6269c51e83ed015e50040708859115e35dc207913d06da0f744e44289939e26fc1208405037e0a22120c1bf139e259455982ed0482264a4b2c96524a2273c4ab83c9137e07244e185cb0f7218bc31481cf03a229c44bd8a2b12ea0afc0588d771e06211c17688a907c2103c3e583c106d610046ca49d5a8260afa4e7d1db01d9270e0e781cb05be1bec1f08292937f29f43f88a70936f145451549b39b12037c89449af870653ca4d1c1d10396262e1ec832a928f4ccc30440298e1a00a44c785f30ec6251a4b8c16f0af500a6014870c92cb0fb41f581bf12c900a64c785f512ae29dc0df80ed0052007c991816d071225c41ec898b02fa049c88b8845221227844bd94ab1479262e37d808512f6269c51e80e1292125c60e581d10656049c88b8845221227844bd93a714b122761bc8dae84cb060445388a9113a211c13293148c170624305496982aa521a4a5c3eb2539251615782a720a107860f0838b048124967de902906223fa23bac7f314f91d0e05781908e1b29dc3fb8a708c171eec203913c848307841c2870d03c20d94314863302ea05e43ba8925141e26fc4e7894b05ea082c4fd87430386280c3f787f5142e284c20385fd0482182a3a1c9cf137e283c31486210c6606fc2e38969069227fc2f9852f27fe4bc48bd85550e861df44b8868a924b005c0128775018e255c4d382e7015e3c8a120c5d10c52073400f81cb25e214bc25782410aa91dd60e08775013e1fec538477583c21c340dd81c102f2188400b8633004a283c4df89cf140625a41a489ff0eea1d0c3a383e30bb24c6c532918103491dd69778a828e1b0dfc0f046178a1e24920f0c6290c4207340e581e11a2d0b862ec861683c329b469b81cd02ee05cc37d81e105c21c341af899f139d1c360e68765139e1dd483b42e183960b843ce8765066227844e48367134507860f0879d05c21bee4c58a0885c307341af899f13c107863178629039a18cc0e881cb06621ea4076894525de070c8d481e10f0a0b8437d855d13921c344d1d07b20660c447e3470d995607340e5902d1fc640e43868fbe928b28245338945150d0b864dc89a705c228224cfc99f1346270c7fc49a3868628e4826499fa0fa28e4801499d933a09bc135903a933b3c641348f26933711dc93e498f928a29da4a3c62f0c521f844a387dc93170b9c4d349678be6171c297910f0f3e15e2094c1cd03a2284c4a58969222e211488489f7280252ac1f38359139d03b60768a77025228244c581a705be0b944dc89671289262e0df897a825327240df897b025228224bac0df1371)) (q (ReplayFast.packedGroup 6 0x27f43bb88fe913f16cc2ef8417082a227c48089fd9462180a4e0c9fd11e62702527c2e7003d23ce3d88411082e10542de871f11e518861ca809f0bbe4bbc38b8a5d0c42293420b84110b6614fc4718901149e180a52eca0b0ff629ca4b9c1bb12e5293e2878a3e9463143c5214a1f872a027a508c3e30bb22de417080531b52111432b89fe9403123c86b49f98152232425d4395872a282a4f5c4a5039526f6a3286a6872b0e5450f81bf12fa26f451f49e78dde1d3449c49e18be645ea260c4c1005a10ec2aa49d98bd62b4242fc85f0ac526f62868960936b117c4158619002211024d8c441139d25564c08955148525861f6895492bf10fc21e801124e12556070895e92a310f4691865b0f8d25361d883a9141122be2028a08872b06fc1ca897c8b23172c30444e985ee0dec996439583060e5427485910a0a146c4a889f513f217bc45780e11362257c202839d141227641f1894c8b230e542c884e90d162862274c39512a21a2c282851b12c2038406f8a27136a13a4202895513430f8c504496187da257c51389bd09d3104420a82bf0b8613a24afc413082a17bc4a781ae92a329fc2c8c95f0be2104c20a85910a0a146c51380e112c116464af85f107f61ecc0c185911342289ca00885314ea07042df8950934316441ca85f10f66060c20b8415156627844de89a10b7e48cc92149e18b2207042f883fb0f66060ca00885314ea16fc4ac4591872a164455985cb0c1217cc2cf859d0382293421794bd183205dc965935e93b3105c20a85c31142211415f8a0a937b07044aa495f895a16462f88413082a16444af8a3f12c313ec46d885b2789257e0708a3e92bb4a5c25d4777a21250045214591947e142451645038eee15ea108c5c9042112061f6845b879230021cac41112ba140c52e85f3072a171c2978a430b22116c2408e411c8a4da42d784c1014a03847ca44818bde060c20b8415085e11fc2408a330382257c07085090162170c7358d91114516462f985c7148614bc20884131cb64bc472b90bb0b5e059c0ae842f086e4d0405280e11f350e562818a150a06294452183ed151e060c2f781c1072a2762281ca7d12ba140c2c889bc8a0725844ae85910a05276642994008b2328fc2e28183082e10543d885ef0b220fb44e8c85b2801140e0c18417082610545008a1113fa27e407085ef1952214c46a8b830aa6140c4d88a190dde48024e6c33b20c125864ae87f712c226f64de87b10306105c20a8a0113f22a0c2e2859110b6154ca558a1913c227424dec5ef13f125860c18a3f149a17bc53b495d92ba17ac0c181c112c22a1c1cac8470822105c2098415113e1ec41ca8e591c86257c0cb847f090639ac0828d6a92c317ac20b841310a623ac9d385630ac2052c3a6896113a20fb4a0089d892c3214c64989bd038227342e28960939b214c4e649bd992626f44e6ca890aa6290a4dec383192607040c18417082a1ec42c8884f0f5a1a944de817d024e445c4b0ca830fda25824dec0930822104c24791a5217525762f58183082e104c20a89eb150a1ec457889e7166e214c47585630ac2052c3a68af30b22213c0e0895d260651c488b9073137a28c409380a90736146ca7789cd29ca293a579caf315092cde54287b1030629d4579c5c503822572578c5eb15d7105c2098ad182aa158c478885b274d27ae20b89eb158b1d4c1f98155161127ae56289eb0fee2742562cac50fd21fc450a4ac58bd6060c20b8413082a2a1c56287b1113e23ac2b0874d0fee49a450c4ac5950e2a242f58417082607044af8a15158a15843a69268958b0fb40c18411082623ac478884714ea216c7b58e591c8606bc07d80f708fe120c7744a87950e29e2547c5bf0382257a543c5c514f92a0e0e0894c94fb07044ac4a778b7a29da53dc401141129de2088417082a1ec438c88f3a5b623ca457c5ef01ca104c20a850509f6236c42d8b82903b0f74398881c914b229407180df16ad229661a80e1162d20ee2f088a7115e45e4452883b09fd06e607481b894eb105420b889e8b03160c2c0874f0ac129c636a81ca94db172c3e74a6ba39251a2533c2eb1fe1299634d81df220e23dc89b82570e4e072a167c2cf013a50ea530cb6901c234aa3c1c5cb14b245b43e383a307ba196c3c192be94b3133c6914a558b8624a2529d2df20e5292ea7187372545291612c800a8c5f0eb489f4017802e18ba319c0170c6528f600b8db6945f005c65a4a21802e3042441c0171105286e00b8c94941b005c64c427f802e09fa504c0171abd25fe00b897e83fb005c0fe4019802e0062502c0171681268e00b8e6884eb005c13a42f3802e0bca0afc01702bd264e00b8af2931b005c4c643b7802e0eda4c8c01715a1255e00b8a8e81d3005c07448fd802e255a404c01714c11c3600b89908c93005c5174637802e2882305c0172755130600b8a1a8627005c50642ab802e2812120c0171b41078600b88fc839f005c26041cd802e20220e5c0170c6d00b600b802c839301a48c84129a34e1f2a076c389065503ae01f8648802f03ac52280eb002d00a62f98cb6802f1c3400b899303c207340e580ed048251e44d1402587ba1d1a00fc3c50391005e0758a7714121fe404f8313025210143dd80eb002e073c00f80250e1a03b459e8029141104a61898a4b05da03ac177870d0556) (q (ReplayFast.packedGroup 6 0x2fcc4c28d24903b310c5778ab31a260afc058884b1a4a20c4a4541b5959e306c0da8bd5130a333a0dacc1b159e0be40da8ab30312101c06892c119861bbc40e8ccf18ba178407183cf026125ae6a680d10b124b02472c115001d2016000880491273d5c0a685d919c61fec6a18893004722c40114893a5de1cbc69a85b303762d942f28c430237218c6c44023880a0f8c0c387b90596224c977931b0e461cb418f899115021d1408d830100460b82449c3e325de2ee44c98723112522c66a68a0d171e224e4c88761277d003e0ab8841001d16263ad899082431c3c090853889032acc5778b651a4a120468945458dba1b5c0e5425199c61fcc6a341b598362b3c59f81b51566330a0a6cd45029a094419c442587fa4c7a1eac6870f090ce619c8bf284a30f544b5814d04a206fc5d182df19c60f2c5b283ed03822bbc4e08b65080a34944e5933f257e300442986f51a26211c32486df03c6294a1eac2f902990d06507864886730b9c67142f998860b946714249879e065a0dac515036905360a68d448353369c7f2414d92d605340d4824904a326b46714249880a324c0e0933f257e1bdc37a8649016a06fc671889307962bbc12485c9132a486c97485051a4a2d944e58cff01c217bc8849213114e3d5420781e106ca1eba124c3cb1a4a2d946008d12829b05340d4c9c119c505364fc896b0f6217d467183cb135a324c6218aef1162329c0c085c5029a172490d81bf0a0a272c4528853221224a44c08847114e2fcc0548195081e2e8c093836506ce0ce463a824907b2077c5d4829b0656131417c414d9926329c4588c430796344ca38884b108e21e445483d5081e2fcc1b2836718ea2e8c0ef8ba91a6a05340a8c1bf16c905365d194711092239442291090162171452b87b101be4c0c0d483411302516c2c4814b029a05441288513010a05f44028cff024e10949c587170a8927e60e0896b92d6027a458c3eb116125ae3fc896a91eb203c47a49f58bc2333a4f1d46310a525ae4b58ce0883b058420e44618a1203844bb431b8f7a1182028c4050f76094c9e682eb158603141ef818706360a6c30e941500a207ba18dc18707be031456183c106360a6a449c3ed1125272e692940116c92006400885c938f0f6461982ef053125564aa844282830504512405d82820172402c1411009003e0a0800e9003050440048f5828223d2485c1411215203e0a0880e8fcb05043f249c18fda351a4d6c7f71a852426058890893531b1498c49a58bde038409843d585c6092c1ea49958b92146c90d4981a20641ca4bed3c51d6a04324bbd129278925ce2498685280d242606f810f105a20bc88488cd25ba4c0a458c3e9180d0e4e1f588ff121221f44588393056d25b617283eb04964d6492c496b8ff2338a4b0d41516f90a9e08982a70219224e1f48b2c8543214c42a880b11260a824acc3e11411255600a853891430e243d5481d8cfe1ee48cd93d92232468c17b94be886710cc9af439d8d0a0e72309ca1b144215d220bc5f907460ea4213936f002d10562fc852f0ba21ee43e3916d0e720e8c1d4801726da109a0a0c14114ba287a209c5d1039e1f1a1ceccb701e601ec70a41419416287c3f98a7f028210543b1839d1142272a1cec141143e1fe43f9839d12a9050650f87f914f2256450f87f30282105c2098a5b149a29fc2ef839d1396511c8d1881d0baa278c5168aeb12fa4b04068874d0d72184c32488eb1a9a211c95a89a8873b287c0a094e5025e2124472839c92b3287c3f98a7f143e050420a88d705620f8436289a912b2382c50786490daa28fc9988a2c92b30e2c4ca495594fe0b6c1d18a7911ae2932479c7670eba072a451c365081d22863988620913f17443e587c7074a1b6c36a8809147a3f9c4c846b78a6a1ada3e7c6bb22d91dde17a836904151b0e36e87ce8c430e243d4427f89da4c6c34083e309da264c35c827e8ba7220c00b8d75080a4f922a0c17b093510460b782e0818319543a340bb81760304016439d8822105c2d985408283282c50f87f3143e29744ac8141073a282c20aca790ff2287a1ceca7f14b64bbc391931b0caa0f8c46b839d0ec613b43618a2112e20b821cec7230caa104420984ed144242ea1cac4071b3d05064ac8395013e18840a081bb12da27d41ce8961144d0e762878a26828318842ef839d0a2a16d42e981411422104420b84150c06390c71f924e8ba716d4208841513f20b821cec39d0ba6177c47987b10ff227d428a8417082a06ec301896b11fe060c45045d38eee0e74479839514520e540dd88a3007a25dc4b981830bd6174c44f48a3872a1ec42088417082a06ec4bb81830bd6228c4678955097525ce1ca80a9016606941ef89a492ab0e542848a3a8eef0e741ca809f028204fc09388f30bbe1ddc4b98411082e104c2a088e122ca184c3a687f90fd625ac9608a18873b0e542088417146629a428a85df0b6a0e740938141231a29421cec39514d216d42ef8515082210544aa86031202233425d80b3135a0f7c0d285d3037629441ce898092ab0e5453485b50bbe1454208841513f123ce1ca85b70b8228a244fc395148e23cc4e3477783061fe44e046218c42287c3bb87f914151dde3bb81a7143e28541f68a430a1e25523bbc777143e06ec3fc896a8eef06ec4c0439d8b66060c2ef889f073a) (ReplayFast.packedGroup 6 0x28665ae80e3163925c63d7849312e2126a507c8f305e61ea225ac767096925c60249304912314848ad425f8c32097a389c5a90e25218e942857a8feb02dc2bd47eba14e4a2c873477381c62d4a08dc5e50235196647987ac85330a6432c82928e2b36e4a7447138b4e1c4c1e0462181c230ea309c515186115fe07180df16b113861e883cf15ad132e1f682e5112109fe25080e51c79014613f8ab3063a0144208c7f5072b1fec3fc8d52863b1fac3f987f91aad01462ff887304fe01440e1427f863a14bc13f83950fde1fd42fc83e10ba210543e586d70dba1ca40e786131b690e5613f831d0a5e17fc4d687eb0bf221cc9a5876305b613b42ba83ad07460ebc1d8868129ee0e540e58a3526dd0e5639987a50d42193432982ef052909fe18e852f0ff61fcc3fc827f21fa35546a987bb0bf2174420a87150dae1b745b4801711060ec420285af114a3eec695427f8ff21fcc18e89ad04fe355a18ec5ff072a10443f787f5099651cc27081c30f760c72270c7f50fde3d3c519818724464c6c592886289970e5420887ef17ce1fd44b88a1907c217e43dd81870bb24c6c27085af0dba174c44184cb0afe05bc0d24411872a3d3c51987730fd61044a37873115e61d9c3104411872a10447a78a3319a6318456985e1280629e2208c39514663d3c3b987eb0376294c6638b4319a633c407085530822215c2bd8817088e2a3a3b9c8732696218a1caca330ff61fcc3fc87731a5634e468c8d551aa612842d987bb17ce32b41f48a0f28e60e5457b83c918022da418ec18901a225e418e43959aa651cc6aa85f91a560e5498d8a6116d21b5c4418e3c941f2f9c65683e10bf234ac2508d3918f628645078af7057e02c41cf884b0e2e26a646789a90f91283e3dd8d2b030e488c2ec92ef14c22da42d793610e1a38f23b9c7f90fe609fc5078d2f1a3a355c3b9873123464bbc3628afb28160afa3b9c7f90fe609fc6ab83e11a3a34bc5078c7f078a291c5b683ed28020384600885310ae2bec466881714a6176498d8a8f0d8a111c98c80a90ee5291e3f9827f1a5e178468e8a0f146606ec57d8a05a8060afa13fc7f90bfe17e4439934b0ec6070c13f88a51466296c6968b6b094238f24b8cc6119da336c569877719111fd667687f519dd1fae67887eb19dd218e5a18b2d0bca218a3f7ccf10fde33b21cac39510e60b2c6ab4891a81e36223b9c97103490e566a992231aa90c760c483d901a24b041ca8407140a1dcc4488fef2232095c35c829b148e0c72596cc1f1b122d0a39ec5d10e792c3e2878cd2950b2c3c5428b3a961f03840718b0e964b17e436b86dd12f2220c0434afd8b2a4e7a579c54523452bc605a87ae938f1a1433c849a863b0c744e34aef8a5e15d403f917a940b0e5496080d1243a22445024aeb85ca2dd2568c3ef07d22cd2567c67b0af52b361728ab49587077ca4140198baa0062547c5e10942141c27d47cf932218ca386c7cf0e192a262db85b915ad2a1e2dc85b315992a1606f8c16944f15e42ba8167241121d643a8767144d2a0e6418d3f29ca2bf2540cfcb0a7a420253fc34502f928661f085950a6a1f2c50c916c94fb194c3534a3984a628e253cc289270e04bc6604437886e126253bc3a3052529d61bf817c8d870f8439686c292a70d9c4a94a25944a02f40164a73a0ca0cec853413d87be00b405c813d034929a60ba87ac9417186430e861b060236ea4ffca4324a509fe208827e907320e412182ee8823059c0ae80b90821138636b92a513fd04de5058b60818b4f64213405183762f9c2fc83df030e175c0628ac328d604f409b816f09c2101499e86f500a21f8436f888289c32f9c2fc87bb01e2289453483af14e61f6c973827909c129ce4db8d751b6a220c3b68a4305360a640f182ee94d31f8421393291ec529761728c4c94b71fe468d4a579872038458d4a538bb21d9c5064a51a39623b42ad4a4d8b2a49ca523c3b526f1290e36f86d903952896512802c947f094c175829294771cc489844e18a46138473784e49467143c28a8d08864b1e9419287ac94631a6434f81ca8373100c0dc4a2d8a6a15e2514d36f136d289e29782f311e610e4a0c4a2593e247fa50fc8ed257a45224fcc25705350e6e0b4839a817f059c4fc40b9817202fa50cc6dd0e8d283e2d98a0e942b143c28a8cbe941f16d46884a0b8e3e1c6459249f982ba00b213fc76304fe15ea4e5c3cf180127060788daa80471764011433984020dfc6ac41b581c2247a0a8c1b5029a054467189f916ca0fb44e588532212211c4538a0b1a86270457783c915660ce45f9840f24860db469a88f918e9282e1f691db17722acc63a8bf324b20d941b38ca703822bbca728d35072f0ac470586d50c6d082e1b692430416211c1cb93bc93fb146c217849493f306fc0da415199c605340da85cb1a26349428481c115de02c415f85c3109620c446793190d8a45b41f08339021e03840a849c1838206d24d6c3e111ad25ae407887091eb3534324489381c604c225ec5b50846180c46084bc903b1bbc51e44818c924efa0ebc877078a0fac125950518cd02fe05f802c836b027c0da825083ab07540eb88f485f3176409f873107124f447d682e0836b053444981b51eae338c5778d250b72178417c8bf328064d7217cc7fb1a8625ac24041b585f206d45778c43103a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211c2f4911d03260a9c0a581270591224e4a28b61063a326444991a293d729cc80e494583762b4a419c50f01c620cc30b47df85c61f7a28bc5170c05224e12586c51821087e2ea821f177203449608649239e50f22f0d44706390e4e2ef85e11a49095612a91fe85f30e4c17c8b628c27143c61a439385f20e4c30987f30ff6320c91180d118e22af437785e101c60f244c28131178a2acc635461387260be43fd87f919010e4e1c983dd05f2184c60d839511f206ec3fd8b350bbe2ddc87e8a0515ed22262878ae68c270b941c983dd05f217fc0dd87fb072a033487e82ed0a422ddc4a28f20872b0b746244393872a0be6309839305f2300c15689ea85f3306c17c88890bbe0f243f98c7f01a22acc63786ef112631a217ccc1b05f228ec1568a3d0fe62bea51ec7f30b72177c68e85151409227e55592b48c270e4c44f8c0303762ad42dc8a3d02a2177c5dd935d108e2404a2385d50c26180a51ec87313d71fcc628489f8726227c4448393113e2f0c4c28c6e913f0e240dd87310fe6511c8d185d5113e206c57d489fa88e17548d186c50fe61cc41c482e50fbe2ff440dcaf501a11f7e1258c1087270e4c2b246e387b20e240c483ff05ee1b8c5d38f930c6d15963fc8c4e8727206c0dd8c1b0bfe1fcc3fc8d570fbe2be406892c1195e16e4377874d1a5a038c28782e50c2e23fc1c9887d0aca0cec15a488f8ff231f2444c1bb1575206e3fc8bfb103606ec57c481b930a34b2404c6171e7e21fa156c4070559039e073914c8fbf1f7c406431591120c52260c5cf09810d1e20087650706056c1a340a789c6029c21c89ea86c70e941b147dfa80a30ca3e7d31d1dd11ca602984408d6f473c52f87488d5305e4802888e8c8f19fc0e5459b8b36168c6a393c08c67338425742fd874a36fa09dc2fd02764bea296c5e71a690cb62df82f7249a0cb409387171ac9104e209889f0daa1b6c3948991147908362ea837b05ee08348fd852d1ab6191a106c3dd080a1cec10643178d52206c18b4413a6d6227c20987390b0f1bdc51e421f9772235c39782b1074a0e8c10f86d50c92072c3ef86770f490e5e1c18bb9072d075e42393150322161c0eb401980321b5436d87cf11061cac35b40198baa47ec9b580190e761bdc3194723a6424052106c72b0e4626445718d73041a0c4a0e7c6f5039d1c8e2ea8a1b1ae62022240c405177212044c983a50e4626446b981ca8e471c8c10f44818c461bdc2404d5b8daa1b6c4044d4794361f824c1d10913063ffa510c6a103c6091a18bc3cf062d050e2bd8a4d144245b209cc139028600b26a2c7450eca0e0c4ab87a89a870e2c8aa48f5a3461cc41c486d711ea1ea2458c4051162164c99e87e10dea23d22e8c52f0ba134fe4c8933c83d307a40164d378bce4d1a504c3dd141134d60c092d30a52009a17fc14b05fd155e2e385569a47179c0984d118dde24ca675cceb08bd221625080e30a12179c4424d0f8eaa30ba67fc441002600444f74ceb983a338634088ed05ad24262e189088667194c1994cdf8ec624e247ec3d911f9296e52d8cc697471fcc6634acb97462b2a62fcbd927e6334a5eac38f1ca109ee13d895a855b0f643dd87312346353436b82ac947f096462f48fd83be28fa1dfc30518cd0df647e83bf06f92dde5ea8cc68a0f141c5bb87f31a5d333e40688731865332e56987fb15ed330e66987fb1a5532d65ec87fb17f117462e89371082932ae29a93a4994f2ff464cc7f317b13256100824298bf0ff47c84c5d8a0e2d5a5bcc5d926360c7c5bc497f96861fcc5b6437d86fa25fa62bcb690ff62d0a625cc890ff632b2624c5ff0fde312c3fd8d54987723646034aab8a0e500a426c181109a4d5a4a2c0b301622aaa152cc3b128a3dfc1528f7298872c3495a8a9298832b9c55a86f115f530ee845906705463eaa52ac2e714a929961c38a64987301048e84c198bbe306202ec06900b92d865ac8b60896b12d4357433987fa0ce2500c483140130de32691468f17086c3c54c3388223122406c31d101913861e284e095a30fb45684c1b80a20542533c25314cd22763ce8d8c8c8f0ff444e43578c8e0d5a132c3d304c907b61b381ec981f196c607498f878e263a4cdc63f133530662d98d8280bb19cc02e4c1187a636124bfc3d912fd301e2dc860297ab1fec68c4bc787d60fb458b4ba3a56a2f425bcc3dd06261f2a5bbc50719a52d962da85b31a192d8e3fd8c4c919b02cc171948a897f16d44178831119a240c25f858b0c052d8660f82e317b10976254825c96b30b941738bba955b2ab42708bc683b311ec0ec4b539bd643c25a3c8bd25320a52094c7b9263617640944b4189a2198258ccf8101fe3b3a3bec77d0af515fe2bf8c3701c22c62094c1290a890d3612b834c901f3e0c76880f71e49036e06d80d5101d2cfe4528158967b0c346e24b3b817e05f259bc71d16c5140e0b48502966b16d42d98d0e883714bc20d4b258c9a53c258ec4590cf215ea4f8c3b5024a27c2369c5f90da52bce24d84950ca23d72358c61d0d612b5e9299418951f3e2c83a80fd1da529f63bc835e8efb14d43be4a7983be256c8914a5380e201d497846298a6a18a251ac8ed1469291e47692cd06bd285e2ca8593149a4b342bb416b82d6285a51aca190cf60912314c7710c5128661228a7d0479188650c80df0c41) (ReplayFast.packedGroup 6 0x37466193b72212229c5d585ff1866147498d82e724b2366c00f8365015202cc62582e116ee08040b78d5b06bd07d606e84050bfe30cc28e92ef2636195462b83030ff60d2464481f504a61b5c2c3812883eb2c3c2ff8c3326361b1462b85e503ea2ddc2da88c918bd07d62ff8c3325de4c6c32a84131ab61d1c19c8b9081bb14740c78c5703ea054460d8be701ba33b462689b9078a132a06ecb6105da315c3fd80dd183e037c46c41f598ae17fc61981f515662ddc28a85b504e2046c62642718ff6046c60f41f583ea2d842ff8c330a3a063c62b8ced003e18b462541f58bfe30cc28e931b18ae1fec1a48cb5165a307c644896510ae037c1fb8b771102356c4a286ef036d07562dc8ced198632d428780e1115504663fd8b0f0bd232d206ecc5703061fec6448cb5165a2e8c60f40d787e20bd41e7818126ba02bc12582e3108a212c674887d10f2163c3da87b7128a0acc13880d301ae03740e381f51c2a07540a581188c5b34ac5fc8c4d15ee092c4b282e325de4c6c68c862d0caa1b5440e4903879e0c0c0e994e3284231c22a7c55d142a153a44fcc1715622edc44f8c148a9f2a1c4fa86031202240c42388310a9e2b2c55188cd159125b638b896e91570b9c49444cb86ce132a41dc8ab294620ea442c5df078a0fac172896d0a1e038c41d8aa1130a092c4428abe95432f240988aa090770d9c41d87ca92db177c4b68bcb192e2b0428a85e892db0b941b387cb115622a40a588471c2a034c4b68be1057e2a925e9c7630f591f2e1e294c28a0f4ad442389010b6a141c301414385b60eb45e983a30ec613b40a18a4d0e5a1f2a638d301270d20ce6788cdb19120fec4194c678bbe319c3f98d2f113e3472633ccd3113e331a32fcafb0fe62b4a07acc610ff631ea056c40501ea2ea405691f90cbe34fa447c88f18c1227e2dc889e98bb32243fc8cae98b7336c3fc8d3a98871c7c4b7489393722a4c6178aba86bb224c5a78c5d2806310a103c35d06be0e9410389928c63316c6968631189d316e3fc8c1f0c62334a5fbcbd90ff22fea406c5ff101a204e6528cae8b072b4c3fc8af889f31ec463344b98022204a150d3a702aa060c1e2801f06ce0bd4150439d873a4b02208ccd308222d0c2ef8c5b097216dc65c8bf70c0611241f988ff18e2329225cc5df0aba32ec2248c810b0a160c2b188ef11e2205c42d84f909723392640c5df17ee180c1f988ff191a31c68bc91650e8a158c377858d09f124be25087b10e3e34dc5ec892f1f4931b61538c6097470fdc5d14c5b98b6334a635cd3d025e31fa285c1270a0a142ca778d3b025e31f2285cd2d0a16341262dc50b197131263f88c60802f51b437a8016984b0fcc1f68c8a944f1d8c51384ec98471eec2fc852f1b9205740b384a7894e130209cc37b027130462d98516854f0a9c62445e18bc23122126c3cf049904a61ef81288e1b167c3864c07989252320adc3ed02b5166e1d4859a9473062451c4bd38eba32aa12ac0bd04a90a861f882a0900b00c4402420b8792082a094c18702511c362cb870c8f4f038443f426b8f4e09ac78b430182ba05a41804bc5a0ba43148e0900c9783427485b853d1fa12efe3178ffe900301040e2880108a52e9e1d18cd082b70fec1fb8c248277056c09d4ba385ea31b20d8c2f506d206c2156c50b055928ae1c1816502f9129e0c684a68a9f153c5e994e5177d153e95a8a2b198204bc62d41498292062c2a74acb959632fa43ac95701a117ee9298cc4894f173c2d784a70981058e0a885cf031217ec0b1852f0aee45ec43a87bf094a15ba5c4c68523cd2d8e854826920e92cd606893fd0d720ac2597c37f26890c5e17a831693eb177c4fa431786d20c5a58cc709165d28fe16581c2876f04fc1ed818705ee0ff41db8d4080575314015439b8ed60e6a09cc2f726261c9c09c46ad9e961ab2393c18d147d0916393824486af0d5c8bb8c3895eb11245f54ae3924e365a4bdd0ff0df10b0e161897a957b1d3c5c445e98bd2301a122c73513220342101c2030d360912555c47321ad29ce4e28b1924750ede8ca83b6947b0b9c5b946fb85ae0b4c33b86fa947740742af90ce94570f4c2dc81948d3b1a7435181ca940b43342af900c8efb1df42bb49f984b247fa4b0c6a5048d25161719014926f2d0c3fc8b6a922316dc2d98d3a91b303c46d148938b7216cc57642f985f2300a419c755122114461f9815517ed0be628882f88fdf077c5d445118ff2307a25ec51109790be60c985ff03860be4165856518451b8e1bd81690ef20d7c344857a85f32d8c60f419383260be460f45e991b24d7210fc5fd0312087a26ac62523ad064e0c982f918c1107605880af17810ab622490ce833f08fc51584d483271fbc17c8193033e23e40cf8147106617fc156873706e62e920cfc19f10660ab61ec86e2833f0e2420e82ad19ba14ac2ff8cd3174a185c481883107b2077c2f482df033d1fbe17c87ee906701443f7c1bb15a6334c4c28bd88dc7101c0c480d125824f6433f825712c117a60ef8387047e03449d68a64833f17f42038833033e0214054824301a251949d689f90df912fe3788cd285931d5464442a7863a17542f0419385f21fbc17c8cf1071225142dc85e3112601443718151063a23e48d18a3b1912336c3628ba3142a1d540588603097e23fc480893722ca)) (q (ReplayFast.packedGroup 6 0xe2c18e82b10f8e0acc38b8c1112de32e40a880951292367c160896082c30ce42f187f3056a0004156897f02c20ffc10383418a0e331a19cd35d108e22a415a8001055a25fc67882e7025232c40b083ff040e347428a8a5501a6525c6338250840f00042ff8c0707160c745dc85d5072e081c15986370ed61b54128896d0f8d0c6e0dd865e85ff19f41af42ad8bca00042ff8c07063a4e741f192ef2636235c32a86c505660ad418d87f3055a331c50880b3097a0ce465c42ad800217fc603838b063a235c36a89930d360ab441982fe863700042ff8c07056a0c749ce83e311ae0acc98d86c50bca33c418d8a111a3a02cc25e8d0706730254448431b87164c6c977865507c61b544c9869b055a209c52782ff8cb2054215ac001175e1fcc5c842b38002336c3f98d3c855b1a6c06b424996ce2f3a10fc5b525ea230430b413da9564edc647412986ce1f2a085c5df0bd103762ef851681af0e0c31b87ac8003000406b85ff01ba0a7c9a588b1004612040a880cd14661484085851d25820344a02839d0eb6264431c80b50e5a04f47978f350252531c92b8f211e3613d41738af4827b0aec57080af17c9042e06b800101ba22c40118481269605442ef810b258203443ad8991016a1cb406886ef19a62f645698cc7079a04c408fc0d30251042e06b800101ba008c28e40dd81ae04f4439815101a21bbc960874d280a000491184070bfa062408587bb06064ff406e86c11466047c5ac82b3110a20ec61a413d8216000406b80bb8bfe03c4452813d156628cc29081c30bb228343b080bb1efe0b942068b7507163e2a09ec8a501e20bb45ac8f808217000406b8303021504a670a81750f5d042e05c887302a25014911840701a24b042fe81890f764ff459a86c101ba042c08fc3e108a2474c08f410b8bbe153c44f40dd81a24ff435f92c10ec2466c59a88730bfa06243dd85d5043e1f1c7b7942681770bbc1c58c3c81732cb488488ff19a614749aa8cdb0b66185a000c0012582035c068875b0172264405a80bb00a20e74a0281bb0b0616e43b08c1b0bfe317417a80dd0ff2310c6698cdb10ea04641b2817b0716240c08582ad093632e2085c5210a46290c9c940dd81ae0004a028c5d258203443ad80b9132202d405d81bb0dde1d342ff8cef1a5a143c41d82df174a0e2c0f18a21047e495c7f940b9800206ec05d8c1b0b06138405c87f91886336c06b8c1f0b72000406886ef25821d842fe81890176306c2ef80510bfe0e749fe919b19a61afc0718809026232e452d842f0b9e28a443d8533017a28bc24c86a5174902e62c185b909c2035c000940518ba034437792c10e9a0c0c6778c4f05ca0fa41b3840f1152211c1249387051202a452d850b107634b2000c001126e02ec60d85df01ae03743fc83ed1a5a500428780e110ae205c28e80b9101a30bc3a693bf0dde13fc2c282b681bb000449b80bb1836035c6778b0f0b6e03742c180b901cf144440640b987be061c12984050e8a4c8c3b28383068e0c6c08585930b3e264405c813d05320b1c00540dd99de0f442db800119a6035c6c989370176306c2ef8c4319b6351440683f3274e0554600885308224fb452d8847085e049c124938d297a02a439289fe800300042db87f9165a442447f861719a5000649b80bb1836177c06b8cef189e2f1c1728d8901be007c42b8c5d1102205c3a28d2d0dde143c6cd887f056a200c280918f000200c47be40bb8bfe02ec66781510bbe034437780d725821d34a028bf718ba039c3fc8b0f0bd20372073ccef1a5a0b9c287883a81bb06ec2c140bb926e17945fb80d70176203406e934b02a24e9c88488ff149e33bc58785b70c0503765fb80d716c203740a684ed0dde18c206ec3f305ea060c9d3801f10a633bc27c8c1e8177037449b818301ae2f9c3a293230eca0e0c1a381510dde164c2cf80e7025235140858c5b122214a415b87f90e3e334c30b892f1202296c47180bb0a7e108427342b79a5a33bc30b8851276d04a649b8bf716c218c206ec93717ee035c2c1935d108a44246c480dd101a4e9c0a6934b0aca307a06ec93717ee160c9ae88452212362405780d708022f9c1c1815101ba2d84452861302510ace5e689b91816261465042718ee62c4a0fac0e1021e3ad40d541299366260462741198dea255c1a087a881bb03743a28d450dea04a408c8a9318862d7a094cbf118862aa208cc7450dde16dc2ef811915ce2224070880915b6180c47f85db221228c417f81aa8233177c6218d210a1e17a206ecbfb16d62be469685b926ba143c42280dd221234ec9d38d45195d03762ef870281af03742ff8c332446035c6658c1b0b7232d49ae88471202185c66140d781ae177c2ff8c3301ba488c66583cf01a21bbc20392c10bfa1eec1818cc302322acc1f0825316ee047c06981308233330c28785df0bfe30cc06e9223199616e406886ef25821d3465a811919da0b9c494883b01a629bc62540d78bbe17fc61980dd2446332c2dc80d715662ddc28a94030511035e2ff8c3301ba488c66580d10dde2d8465a935d108a21f40948c4d19da035c12583eb18964b5c15b41298bbe17fc61980dd2446046466540dd8bfe30cc28e92ef2636195406e84050252005c0a8412983ea0374202851d0bfe30cc5d58271196a094c972812884e307d462b8ced07da) (q (ReplayFast.packedGroup 6 0xf6e42b88170f4e31ba1eac9ad07a71fb463e400180021ff21e8c0010ffd0f360008c76876f00045fa4395800214621c9c0011a290df61e9874286bb00040df8c76868f00040e08c7686834edc637433980de507218fd0c500ce411a18ecd0516f632e218dcaf90fee2bda0eac207037307540dc43198aee48442bc4313a17e4abc79942fb8f7a1efc0e542dd85ba1a945c842e185c20be654c80b315390b860578b7085bb1a7c15a89950d4a2e6c5ba8b9d01c60b740de887301a22a7c0a886ef0792348a16ecb75173a038c57582ef01e23e0215ac2b5056d0b2e2e58a0c856f101495f42b58b124cfa159c65327410ab61d1925c8553194c11a86aa82330e2c08c42a788be4ba433d87ac851705ec3d742818da6269c281425b84b62c7c38c8b2684b71c6c59b425196a61c5c3c68deb21e5064e0c98cec848b1344957421f8f9e087c87084792189087e23e8ffc81ff03fc7bc420d951e04040848ea2826f04dc5b742079aa633b43f68d5483d307a43f487f1172907a65da87f7172d06c607081b083ab1fdc3f48cf083772eb43fb8b908373355c3f88cee834b135c5a0419385ce2fe20c3c2e703e9058e1009500807b000401e408b88d2022a0b0c7ed16d9057e17283eb281e50fa09fc1c1013f000404f41318de234b208fc65d0485046e25f8c1e82170afc63440f585ce2ff2074c0e11939039e0468a2a81770f640ef92e51486520a05cc3d906f61c9c09c82f7249a4c4c0f4402b80562a32005c00b163502b61738b0c80a30b9c5f8402b81c62a42011ca570017038c06f8b5a800317fc000802b063a301c00582cb285a3182005c001005617fc603831d00161fcca16865f054e468c2dc83c91a3a1b1472880b11096233c98c8d2e80170004011802b12fe064c201831d0f7217fc6038c610bc21cc48d185930b2e0e240288d4d1472094c227944105f606e40748a2302be0a2c005405180562b4c0008c6d198e0c742ff8c0718c2468c3628ca72662334a015c023000200ac02880ad24460b2c59140ad8056008c0dd8936805702b405c802b083e468c39888f50712206c05c80ad00561cc41c48f4502a2177c47a88f9083e008c1ae402b817202b4015802300022aec59183c903264b04068887309021d6c377839318de31a44c88131016a1cb408f40b9815a008c000888f126e064c96080d1048a0e243ad8af1132102b60158023000217fc61980f518ae332c1ee819301a20e542dc83c919861bd437b8b771ca20c4c05889a9109500ae015802303762d0a028c0230bfe30cc9118c56805700ac02880ad0176107c8d186c5017222c45e88bcf0492087a05cc0ad005600040c980b8815b014401580230002223c5a18bf70312064c96080d1048a25e41c48af080a32b4c028802b0176468c36280ad00021f7c17c934b13ea17a205dc00118c1014601185ff1686160c6678151161e042a015c023000217fc61980f518ae332c1ee819301a20b7437a86f716ee0c4c05887c90d8a087c6694023800217fc0d38023063a301c0158a3f285900ae000802318c217fc603831d059647c2011c051004600ac05d8481146502ee0288023005602b40d380ba815b000450a841f18c100ae011860100561fe415b402b961e008e02881a70bfe008c51f80ad0ff200ac52d85b5056d03766008d2c815b008c02881a70bfe28fc011802b00a2069c5aa939d015a4d2c1db80e702a102b6000811b05f1008e02881a70002223c05680dd1576008c05d40dd800200ac0568c6907da0f246008c6e815b00044478051034e02e4011939c8057014406e841f00561fe41f6939d07b651ac2eb813f17ee069417380a91b3634b2015c0dd034e014420f800100560f6ca3585d7027e2fdc0d280a90a4a0be49a580ad076e054466e80e680570374028841f0bca00042c18a8902c22fdc60d811b0c060be447f9109274e3174015837c82c3014400080af0a4a0be49a5810b02a1037602881a70002223c24080bb01710146028850f198501460288b770b6a17fc619800101ea069c9ce818725de4c6c09f873b05c2037465a828b0502046c17c840512f213c206ec5ff1866000407a92ef0e564c6c0c38b7707ba09844b28b7905520c7c17c825b28da2df49df4051800203d42ff8c33156601443fd83ed196a0b9c0ea8ccb027e0b840548d9b198501462ff8c33000203d455988f90bca336c2d98cb50bd2332c09f82e10152149417c8019041a054430188ff1202442442393a713724d745e6400180020374653805104a2177c18e8ab30bfe301c4d68d4d16ca0acc29481630fe6347428a81610c06197c47f89010bb24bbc98d910911c6283438b86d70a7e108c0dd8d0712fe1a649d380d71371058e000831d01ba329c02882510bbe17fc60389ad05662acc50a81610cbe4bbc38b85d9171e4c6c6788b651a9a3064301812711fe06ec170910912fe2cb41458281278a20cc1fe80d31445058661d94e481bb0004156897f06360ad400082ad12fe0f342dc935d1092211c445890106721ecc3f985e302c2322417a83f5109a092c60f83410002322417a85b90bfe301c06e82b3025e304465c93770e2e0c6400085ff180e16e406e82b3182232e41c586a50f5a441418e85d51772081c36a89490cb20f5206ec0010bfe301c18e872f02c64ddc06e8cb8840f100c00085ff180e) (ReplayFast.packedGroup 6 0x9961c9811902161004504826482bf331c0af8d1905fe1fc468e42ff9a320e4c08c810b03822b8466383c909d2326c1f4836b0fee346c1ee81bf115e2d3c61882e5083d057e1c985f30232042c1c4815f1a3a2f4c16e851f03db289c2ca921a82bf0e4c08c82ff021504661818cc702160e4c0e08ae102be344c18b81bf169e0fb42018d1902322e6c1df8d0d29ca2114884943f27ba30c406981ed14ce0e7a1dfc393192634742178c3105ca0efa217c1ed135a0e7a1dfc7b307da06043f6893f1a36214c4d6887717ca02bc1df440382be344c1c98317037e2d3c2f583ed03822b843f887f71a3a346c155868b17ca141468480af05ce06d218bc15f1a260e4c0e08ae119360d9c08c8d1905ea0c5c686415f8726095c201815f1a320db41e283ed083f103c453910928023422201c15f1a320e4c17382e517ca30c42018d1d080a256413244038fe234620afc11906ce057c64d439f97ca0f241c9818f015e0b9c06681bf169e2e6c1c083930b96324c68e81190732214c42394e503223434187830b106a1cbc793822f1e310e6610083fd2992100c9e241ed8726324c0f68d1c86930e4c6498d1d05ff476c0f6c7ed1a35057e1c9841f0726324c68e815f0216476c68d87ed198d057e0b483930be61dac8bd8d0d0ab606fc5a78c931a3a53944229109278a0e4c0df8b4f1736080406f8c3082330e4c0f6810b073e346c2e581bf169e331c1f68119082e07046868ae129ca0d244238c9b115205a492c82fe8233046464d838302bd04661c981c115c2344c0df8b4f03da042c08c83991a19057e66381ed02160f141c9839f1a3606fc5a78d1302be30c40e08ae107da172c6498d1d085e3434a728845108e442445494c924b2052c17fc2ff17c910be1c98c931a3a0fb446b89ad074a2f9492c88a713062e6a1cfc1ed02160e4c663839f1926070464d8ae102320d24686441f83822b821cfccc70fda34720f6c39303822b846638393079206fc5a783ed03da103c4539109072606fc5a793b71a110d261c9895329ca0e7c68d88470e2e22a4984948f17c907b616f839323b60e2468d82e705ca2f946188b9b03be0f641298293220e02a436287ed126a347438b82b515e20ada08cccc715c212f420f8393085e042c1a48b4f03da344c1728d0f18622e6c68e8119267d10be1c4842e897b0d941b3810b085f2e6c6bd8d98883f0fa41e4840f114e107c689834903da2d3a20fd10907264e9c12b41ed8726171c29791b10216105c68d87b10fda34749a58dc91862052c0f644179ace05bc4eb4349837e0e4a17accc71936346417a810b0fee346c1c981bf169e1fc41a48d1d04ea344a17accc71a3223e4132c7f71a35095e0df8b4e818b17d41d7825304ae031495f426388be4ba43408938849b0d9c17a824d0b7e098c132812885ff0e0c50686c30c461da417f80d6882b172c6b044138e6e4ffa208d4ab19a50ffe9438e150ae601fc90493f887ef0e1c3d643f58c7a3b3a1dbd339276d06b628d859083430edc0d081bf161906865ec83ed027e2aa41e48bf30bd60edc1fb8bcd19260e0c1fa8bfd05e20bb40d083fd04021fb40858bfb0b960ffc422910927ba06b4201c0d302962cbc1ac83a5143618ba1ffce5129ca100a1fbc3c90bd60edc9d3815510a6215c42a8847102e20547288be50b920fdc5fe921b132a14145ef8beb0892038428089e7130d0fde1db8d0f0fda0fdc08543f597b20fb41db8c9307062ff41fa8bfb23b6042c5b983ff10a6211ca72828908072fc41cb8be487ff17ac9ee893f035a034ca7f8bba87eb1fb45ec41a1876e476c5fd81a107ea2f320d0c3b723b62fec1f685eb02aa4fb409387ed03420ad45fe43f7a3b62fea1facc9327050f6e09c924c87ab044c880819084b70fdc06f8723287d04de12d813687a709cc4bd43cd955e02bc57243b993c652aa1aec18b0b4616a40c6802d017e01ec2bb43478772013419543418bde06b214ec48f0092110a0c3c6890539042e085835d1645042e63083cd068231d40c38c7b07a631f40858c7304ea1fc463f42758a5e172c3dc85f3129a10542e885af0d76105c441827512721a0490b410b879a0f4c63e85cb030e31ec1a08c750be60d1c55d8c6107920fb42df83d518fe2f9c62c836b0c1214141ed8c0305ca037c207892911522f0c4238ab302150f6e1e6834118ea17cc1e98c7d0b960d1c55d8c61030e0f5463f86090a0a16fc2028c6f12b203844558bc287ab312463d43d3830e31ec3fb8c60830f0f341a08c75068e2aec63083c907da0fd44299109108e229c15f8c69030e31f41ea8c7f2696337c6118c030d6e0b944518f44830f0f341a08c7518c20d1c55d83f510a6211c15f8c6918de17bc2f985c90c12141455983d31786052c057818687ab1fb463043d3879a359c5598c7324862f0a1a0cc6106820f6c63f8c61068e2aec4298847057e31a41ea8bc315660f4a1eacc6107da0f6c63f87f118f60d1c55d8853108e31bc07085eb015e0b9c921891f18e614141e68c61068e2aec4298847057e31a42e483db0c1231bc0708857102e31fc1e486cf18ca258c2c2935707aa2f0a1edcc61068e2aec1e685f507ea214c42382bf18d248f41a38abb10a6211c15f8c6910aa205442b8817079a17d428d8c6f18ca03841ed86ef127224cc3a68c5902aa261a1fac34118c1)))) (q (q (ReplayFast.packedGroup 6 0x34b2191c33306463d844348f688647019c191885d1ea23d7c3808fc286673e1c4348f968647192c033885d10c21c0448c81c90da243e2076c2db07620e8c1d6934b19be51bc2fc8763082603b42e489950c12297c05d8323070e0fdc34d832b275a29940e58235080e2d849b783f50ad605f2191c76305b60eb41d18cdf06660e243d640ed8ec64d2c16d83ad0746104c1d78cdf23b603b41f983330f4a1eb439a8323240e441c5b0433385ba19dc355873506650fce3b1934b05b60eb41d1841301da337c8ed8c93070e0fdc1f98a6516c1104e177838707ee08bc19540ed85b60e8c1d680ed08260b6c1d183ad19be1d8c956832317ae1eb416e86770d5608d405d83f5252a05f2191c38706461e9416e92ba8833042c20c8bd8804b45b401287c682bb14bc577917b02ba129a2c3c2dd013d15ce3ae8a2c8acb408c2af90f289cb172414b943509c9153e5668ad28a3303cc1c9449d90fe02ea014c029013d08362e3809e810314fc04f40298d12020401440ff841a2a3c07f8eca8863040474e43cd879a2fa220ec41d086112067568eaf02023a6a227c0bb0d4e117c7ad4449963a4d6a211c69d048d087e10f849d0175106e2e5803c880f013445e92a30986234a1cdc39b135d0fce4ba920687d7112405d43b7890a4f5a0f4c1e917662e4c3f68bb08727126c1c980ba83af01fc91a41919eb602ea0c1c423017502e622780b8825717cc29780ef1ef6106a05dc0bb197103960588c0881bf0fcc60040bb813e070405d80df0a3102ee56d854f0256037c68180bb013e2acc0c8815101ca0fac70c8bdf0306214c454943f24b22d341b684071412042a0c8c0bb18520b9406f8d030a9e2f9c648836b0176301456d83c9081e22a40c1c12b15662f7c42381d72486042c47c8cfc8257027c09584811922037c68180bb023206440c180df057e212c41880b11a060b94a4587f719f106460c8809f076e0aac68343b7857e212c41880b1017606442b28c2d177a0eda2b2c0df1a0602ec04f84011412042c70c8c2917be0db44a5448187920fa406f8d0306d60394172840f1152211c1f8c2bf0231039605d8c2881bf037c09f8adb0176027c2a78c93192238646148119057e211c454812918ca476c07240df827e027c2a780bb01be30a21dbd48b19f5060e3fb8c2a8177027c0e08adb076e341404f854f080a2824632854f0306120468180bb07e20fb41b692590aca229a1dbc3b70a0a0fc405d82e7015e26040708cf6876f0fc405d83b7027e2b6c9ca88450acb44249db8cf6876f027c2a7868b1a09060e2a78405013e0fc41f680bb078e0edc08c8d051342060a1dbc3b70b8204621dbc3f10176046405986c7076e33da2a7c1911a0d0fc604f81bf169902ee2c18b4d0322341c5ef809f0bea10144ac84270fc21bbc3a68d0519ee1fdc07093b70bde340c42b934b19261d6c40b8151192222b46178119173202ec085431d82f215620c8c1910fa20c720c8c191078e027c2a78bdf15660fc20c8c09f0ae615942c1813f15b6027c2e583ef15662f7c89a8b4d015e17c467b93b701c2214c48f88470a0a0644921853f024e37dc67e4583837e027a2b9c3f10acb1fc4681455b8f521c543d6454f9a061fc465c43f1837e0fc45a6453f8b2a4892292c5f3128d10c615d8ab687e3046409f91db02160f141f6818395b6300467b412b83822b6a072c1bf0382037c56e8adb1926324408c8cf707e230045a640df81be324c64885f515b6172490d8505037e060c085812b19ee34145ef8b4d0f620392095ccf705ca0a7c6828a1d08622d344c08b830bde02ac4298803108e445c5cc880503be04ac5d48cfc83070b941b387cb1152211ca728cfd18460534172801f1699037e56d91db0d16324c64881bf01be060c5ff8b111c32304c094801f11520544423827529ca309a06fc29f23b6042c65c8e19192632441b387cb1152211ca7288a722120fc40df81d70a7e007c06f852502a114fe5a5930b161514966c781428307120428f40e5970621640728183131e18d46888c908a434b3c1df451d8882505c21f45199a061fdc6824517807609bc430891913d91456889865b03c2153425284408a23454c8e0416387fa058a283c10b0a0e354c38f8d3889770d0c7a841d783020f1405781d6877f128428484ba838704fc0e143939a4e0e4c1df8ee48a1f091c986823c8a1718744cb45078e361c7469d43cd84c20f321a4c7b9069113fe27c89b084930aec12480af159113561ec83e109a913e64e7805327fd13d633286690cd6418a278c6db14e113b6024918689c3201c21f804902f9132e84390e11dd208e4177437986f216aa201c403173912fe69684bd8fda34ba218ccf7185203945a6442f8b3e18221cfc6df073d107e1328b9088073b0c58343bf88e23bc21cfc43120310e4e23e8aaa86931eec0ea41e796ea079c5ce4317a6de174a08dc11b19e10c461d18be285ff1d4c55e42f58622042a0b0c16116d509965d687f71755095e5b4815f8fee2daa08cc1190216331c0af8d1304ca095c1a48c9a84af0e4c0af8d1304ca331c12b83930232042c0e08ae117360fa48ed8d1b0b8a0e241e493a70bd6055442993ed108e24c4093935720e62f9405481df06e61f145534265872604640858cc71a321fc468e826519360bd468687f712d2346c5a784071411) (ReplayFast.packedGroup 6 0x84c12f81c32271084e2ba82df0aca094c03b8059010e36ac08482d5075a0e8c14986af03d6027c2e4842f111907aea7192a31496051c1c4832e82134af41c98b2523b9021e2ba856504a6016403b858305be021c08481eb07460b44156829318f2339c2df85d683d70b7c2b2857504a644bca19408784a650a403982130526025c1d1801326fd016602c80868213094c16b82d5193e29da043c077010e042404f82df0aca2c94355867b23ba15d435782b525b207ac081820f9e5a0fdc79841eb9dea3be43e98bae8213147c2ba8565010e0b7c90c8ab303d6083c76e83f51dca4af40848c1c841f040c104c0bb1e5907ae79b81031de10426a368d2880b3160c04f8077010e016416f939702f644bc2b285750a3e094c2e49433075a0e8c1d98405055a18140bb829305321b8436c84c5057250a42d7832f05ae1c2c3a092d108fa1eb2043c08705be159428f84cf052d021e16f925b29c64f9c937857480ff159414b89170ae9016608480771a0201fc02c810900ee027c0bd820f285626ec3418687181a05cc0a8933f0f5a0ebc2da80f905fe3eda03fc51f0212027c2e3807705be15942ba825305a62acc1d18405052601fc104808680ff169404f85c700ee147c27385650dc234a202cc10900ee027c2ba89270b8e0b7c9cb863319d60b5c00d807f0be614bc4e78aef09464dbc02c92b10ade12ac26282970ac9037e5c68a9b160a2e545bf8b8b07ae037a084c09f0aca15d408483e111ae22bc0d241098aca01dc04f858305be147c7e6912f010e051c084829724ee2b5a084c5650aea094c16f93970dbe131497b82930756144469482b5089e1bdc99f40878aca15d412982df0bf648c436f86d90b3a14c40e58d29080a1bdc9a6808680ef027c0e08583021201dc0d441a597222ebc3f88baa80ef04242c18fcd0212160c04f85d51fca007403d80f10bbe070480580770bb2135c2f086f70dea17d416882df1242131c12985c9056e4b642f185af021e07ac1ec828d034a0e340be854b23250e363cf838c87732e1454f8bad07722e720f5c921052a07ac50545e38b060d740a88b85160e2e740aa83eb1ba9178669483e10f99177e2c1809f0382176426b810920163f9400e80f104a60b7c5d38a41080a1f3469445d98212027c0e0900b0b922acc30485f51a51175602284da8213027c0e08583021205ec02291c7012e369c2ea85bf0bb1176e66a80e11689176603880731f4e3dd47c68f59089a0cec5c045d79f4e3e6c1ff8fae8bab011404b807500e60b7c26885750b7e094c16b9433080a4b442e8cf951f360fd47d741098212173e2c185be8b83334c0708b428b7f2e740708b068213027c0e081091d5116e62dc85bd9f2a02ec1fb8faf016e3e6a2dcd29b120a18642578faf082a3e6a084c10905be15942ba8fa70b723e5405d83f71f5e3e6c49392d905ae0adc96845b984a613445a38da7074652a22dbcf370b6b3cb41fa8f308b674ffc847855689734a8c7a384b90479156e050855a8b573b9c1f98eee809f013c2688fee8b47042c5d0871d1755166e15b8b19267d163e29489d88b171c443bd458994ba33b22bacaeb1721159651e8b9085ff0bfc5c387551765156e26384aa8a7f278404f451381de027a288c5f311a5143604f853f0c89140634b839489fb07241a1875689774024850855f2171129e92d922f27be223205cc3fd017111f6384864688f74edc57444798db619743e3447785ae50cc3ed923888eb06340c58a2e88e72bec3f68af888e3165452692cd0c89043605880e10a120434416882f2212211c237cbd528010a462e3829088db281485d446988d21a42215c469085510a6234842888ab11a422a439588d20e5205dc47b0175022604480ba88d7144c05d444d8a1a02ea225c479017510ce23b80ba882b11d405d441388e602ea1ffc47101750fde23780ba87eb11b405d43f388d602ea1edc44d01750f3622580ba876f11f405d41f58bde07d209ec55302790ebe2b290d6870f2abc1e642e38cd6144212dc2e304b50d1e1bd83da826304c46ab42638016098a199c38b12910c962d6870c864719ec1db4317890a0ffa159c67d056504862b6812085b70eac1a3429d8ca20a72138c4150079082e1d8859a83db282401e41c3a3b600f20cdc0110865050e173820a821f0bec4d140ed8ca21ca202cc5c70be6278429793ff0d0a155425780110a29002e02c82db07620e8c9a58cdf001617e43b180ed021e050c16e8677275a1bf48b68a5f0d7e47741c5855a828701643b187a50f5a03b49a58cdf00161adc0ba8142821f016466f85f90ec61654526857500fe482416e8a6881db016416d83b12696337c2fc87630b8e30342978a5f062d016643981c2805714042c584fc801700f42fc876301da0c9416e81ed0ec603b419282dd19be19dc16d83a3075a00ac7a586ab07ce0ec4439934b192617e428291db0a3e1724005402b8ec603b419282dd19be19dc9a5838723b1002e0788a5f095a049ca3783030f0e0e1c1fb869b0f524eb40e587170e6e0ca491086b30d7e4dbc2738527015205bc0cd857b02ee23b405b823d00b24b2c16f8261021e002c0158323166100ae138802b0b7a199c839432386660c8c7af833b1f1d0c8e19e84ba801703c4599800b06460cce7b68f76821f2294087891f105e17bc4238ae720e6)) (q (ReplayFast.packedGroup 6 0x109c52f82c7059a08f4a3e81bf046d017e0f9805f037b1a8c326864f0002194c16f823d0ca21a841d7823b050e06f452f43af8a46147c2e4806f0547160c11b423b85be0a1c16b8588846f3f941a584e680bf07cc35080d300be089e2c481bd85be193435084810325017e0f9805f037a034c35182df0a4619343279237044e297c2408bfb0fee2f62113c2a301a60b7c0f982d7189e1fdc60f41bd81a6000432982df047a1a8c291864d0c9e1a84173823b05ae097c8a08a6d080a089c1698a6304b2042c1308cef19a61c6c070899d168606f49e7405f8c321a8c0f980010ca60b7c11e920f0a461944326805f05ce08da11dc26116c108de66980e1037e2d0a113c2610325017e86c90c728624122000c64d0476017c2f2800101fa3bca0c2c67309f9017e11d8653046e3af42f2800100be089c11d864f0c7215c4134885d10c21c0448c85f90c1a1b3430881850f863b2211bc00101fa1792000c23700024a1c11d8ea900be08dc00092870bca194c326864f006e027c7d88fb51eca134c3e1826910c224641ef860c80bf08dc2f28001250e194411d8edd01fa3e52000c09f075e08ec3288edd2176193432883af218e1a84327864d0ca2194c2f283af0afa19d491b8639207e432ca06803504d2134c6a9805f10ba21843c483370e0222dc86692c90d620b943e880008afb089c82e43af8d4615f41fb85e50ca64104326823b075e15c4430891904d2193c2fd90dc8afb08ec7728227047617542be8ec68bab21742f2823b0ca619342ea85711de5175611d8ebc8afb1a8c327864d0ca608ec2f285d500da1c04964857d053e297c75f85e50476193452f8efd04d215c443089190bf717e44e945d580da175477f804309a6217438092c90afa0a7c52f8f008bf312b411b86a30a3d08de3298599047619441c690450bca089c11b864d0d463ba42f8906521c6134c42e870126fa439495e8a728be342fc77483f7219d17862f090c08bcb194c11b90370476194432786a3212e0a5494a900102f22a040758fca852b0a5484245e396de038469845df8ade4ba2240c25f146d0f7e2568227046e08ec2cc86530c9a1a8c28f90450bbe0984592806710ba1c0484385e30902297c51b83df04be369c0df8fe48bc7186425781c11b4d12062408ee31d8a499c776448187ee12049be905e8bbf12b428f864d0c32178c25b84ad0a3e17942ef813f019917a676683f72105179619a84af299a36aa2f1d0891dd6178419a80fd1f51178686883f71dd5177e74b83f71e5d0ebe1d78ef28bb324e415b8a5e8bab410c1fb8ec08a83150469d45998c9a193c35186a10b3211342d545b586362b4a2d5cd2b0fee334a2ccc09f246e113469645419a721fdc66d44f78e52152417fc61905fe006c257448187ee112c869447987d6334a23bcef30826436222dc6db087211e439c8a030cc1113e25f8cd2865f0cbc86a8eef07ee430a218c4f725d21f9a217d0ed21b21054779441b9de60f4686380bb21d90f1e77983b9a18e0ebe1fb90d8873f112c863438da08a4d240218eda865f0cbc85e84131dc10cbe22585aa860f3b5c855841321450bfe30d843909550b761e483c715510b565f382d1013e172c0ea42d18ed605a4526403d807a171c2ca81690b2615e420d86070b920dec27082d5043e22743b585770dc60b4416e82ff11da166217fc37b0ed61b8c0df82f707460ff41aa86ad0fb203344e042dd82d20dec17b88ed0b3229ac1d1822f0d590b5601e816908e10b462e6803c840b1c2410242b989861522156c3eb1f310a662789236852b3b3c1fb90808527424484083f52109097e1d191c484271ad448541ef8a9a31120f5d2cf01c906a651d90e8834b3edc7ac855f1f35042616e849a80b306a402c407786163f6202cc09f0382160c02c810900b2084c049808f034a027c0e0858305be15942ba829304a60b5ca5484770cfe0e8c2028273052a45040f78d49144a01da0d2c1eb013e15d415b81a483d707ac2c1809f0382042402c41eb813e15d415b856500b206a4109817b1a521eb434c82ca8353016404f81c10b0607ac0d48fcd013a265414680c68427084c16f82ad01fe05d414c8179090204542e785750526159412982d3080a0b4404f81c10b060b5c6d580a9034a097c1c98ea50f42241c75542ad8aea0a4c16f856504a60b4c202821305a20ae414c82ad03490b4674f81011d890ae619d8b84855b15d414982df0aca094c16984050f0e084c6d580a902ea03fc2e782ad10da34a445b87c1081a0f42156c2df0aea0b5c14f809f0382160c74f92c904be3a9214cc4311d6d0a4e04f81c10aea159402c892705be0a4c0d28253080a458ca198af28527016404f85830526265403b429380b2249c14982990d32150214cc2930d322b1a149c565013e0b2c694428d956634a212fc5650d020b2c1dc8b06842702144e241eb813e01640f582df0aca15d41cf821317222eb43fb8bab056a34a2109c253060e1b8493741eb8b06027c0e080768213146c03b40878d8a039203bcb9102322e1454f8b07173a0fa422d405980b201dc16f80871b560424493941b0725042616f807700b215940438dab021215d412982d5075a0e8c20282ad0526084c10f8b4703d61b840ea42138aea159412982df00ee01640438dab02120b541d1829305320ab42c186af23de) (q (ReplayFast.packedGroup 6 0x3a41a281e984e20752074cbe701de00f43148a5102d205f41bf86af01d2064422e81c18a3e0a640ea40e994b203a2077c09f0be60b5430440c18d5e00048a3403d813e2f9c52881690be600f406085c701de45ec97887710ef223b42578011025605f40a382fd03822c84a7081e1848607a20e0d16d09e2147a095c52f0be605a48bd85c706f61aa40bc812b0521030601e8a5102d2085c1bd837f254a4d8482c81c1018215ec0f0819081831bb42e59361254a17cc47682270af20d8c29a80c122d9089e25783350b9607341f092cb05e2486210bc03d17ce29440b4817d0382488410b8191043e23b4303835f0ef212bc1a28327065251a412183b1076615bc19281e8842f085c1138c370af5089e327867b0d4d085e2f9821711da02dc1af834522de227210bc64f0af615dc3b8889d0b2a009201eca5102d211c40bd8a470af6507c3b8803d042e27ec61b8024842f00f40b485f302f6291c2bb85a50af61de43b8941f038211c4528822709e22acc8b68025074a0e8c32d835922ba471c6fd8fff042d089e0b485f308e2147c304403d82d205ec523941f14a21bb40b4837b148e15ec3b8803d0dc617cc3048a510a3e089c278916e844f13a40ea421796c20a4a0fbc2b3042e4242092c1bf0d5e00042029147024a1f720f9cd17000208fa0dfc9bd00021aba0dec2bb17c202bc56f4023804615fa0b3c253143e0b4a0a7c4ed029104de37690dc824b19dc52f86a681ff152c95340cb8f7617f42d740898986014c2a48f4680f3172490240678cee1abc35592d1016a1762032d0c721da0fd486c402f88d60462000c6530b3200bc82280010ca2193432786a30d4218e404f923700ca088c11488ed01120cbc2f0886112321f0c03382691aa61b2c5fd87970d6a2c9407f82cf060d019e2f4907e80cb193432786a1246e075435086a30b320004017864d0c9e194c82286510c3618642fa9065019608e4907806710ba1c0403c8a5f27fa109c0788065054a2d849649082819717d4326864f0ca6166401790450002194435186a10c3218e41c680cb275212bc94a89cf0c1217340be8345060647240ed842710ba297c3808078819700bc2cc86510d4617c2033c0672136430483f90c304d21034186841880cf010c0338b632522423413490ea811341141c6832f2522426c84f83f71da501e614f92c9219e483c19a84af146a006c00882eb2306032ca68406587464b82017c0010ca61944326864f0d461a84291851f0b9200bc03c813700ca04949d492951eea186c763808901ee37fc82d90311bfa41bc7fa8f1d0f2e156c945856f067e41c2092c12520b90196291822311da053c14a923701fa017c03294090f2e354a0a7cea91f2a0fdc7cd41378c9e00bc114906f000200bc114905b0f2e1a84351864f0c9a00bc2919237139208a403c91df044e415203cc6a100f2272411480d3005e06f482940798d4604dc30c8335005e01e4092cec707ee418203cc6a30a46193432792370ca2147c2e481250d424b1403c823701a2075209bc6a3005e1944326905d0a46147c2e4807905450496052809d09cd00be35086a3005e148c326864f01d348dc0ea403b8f8634b2017c6a30c9a193c00086510d42186c30c823b024a00bc0a7803b08be017a041c0430859017e76a8137213900ee291923717ce03a402f8287029600ec70a8082829f00bc30c80010d421a8c092823b0a4617643dd851f0b92194430d861d066e1e0426f855b1daa38bc84e856f026f0fdc850402380461fdc542405f81d2137c2918287139e08c428f85c90ab6017c09b8b5f01c2348209bd00902de2f02074c5230462147c2e484df0ab6017c5308f8c80bf1eec0c492c108ce3852017c12504761a8c291864d0c9e48dc02f80010b321a8401793a9252a0c5c5f380e9067640947ac8eb920521f0c07b87971a6207d45b740e9995a0a1c01d808382be2ca201dc0e1194100be00086a10d46049411d864d0c9e194c328802f0662148c91b81f300ca1e5c0df816f010629ac01d83b90b7a1f0c2f1403ba8123ae419d8cb2805f193435185230a3e1a8432786510ca6000402f92370f7607cc11d81250c322864118823d05d6101415b933f057a03a45f38337053e12b42cc8639037e04fc58a8aad005e14ec2ac8ad7024e05bc0548eb303ee21ac437916b10ce1d6401d8065a19643741fb8ef6807700ec044811307aa20b4884879706ea11ec54a403b885a4a4481f402f8a4648dc1f2851f0b92054419b81f30c36187429c816700ca07dc4358871005e156c2d785071cfd00be433806503e6071c27391ff0b5a0f041a98083005a00bc01d80f7026e036c0a78f1125223c5209bc1371e7500ee4338e9901361f9401d814f026e3bda01dcebb00763ac20b3c16709ce16b41e08353010616f475441678ab64b2c2dc8d5d0b5d03a630c861d0f02273c0df813f07ca1c4c322816706020f0407485bd1ab903a6074810b06d20d9c2ed40e9966203840748ac1179631546428143194508f63dd85c90c36186430e82ed14be095449c8933084e1e0418889cf027e156c06181491675049611d86a300be147c350861b13923e0409293fd1149049632886a1139207cc326840509020b4c1da8259011a04fc048817702e6031c0169253024908ee351852303e608c4326851f0b92000432986511bd2) (ReplayFast.packedGroup 6 0x33405084e8825704ac2b240f58026006c04b40eb82e605ec0bb855d0122023404a803d03e614dc016809901ea03ac2be819f02fe08d47ea417f83e2428480990d702fe2794830419f833e3f4a075c57b0aba1e1c005876701d608a411fcfd51fa608d61fa8fda8453067c0f890a102fe13d42f0827300c905fe86b822128520a4c0bf904083e30fd48589023022a01ac34a880120d250a4823419fa13a403486290bb0d2a41741109429052640fc0bfc40d06ed03ae2bd85a10aba08e411a82290f3a0cc40bf80eb033e41748068695217503ae85b903d20122f04075419f833e4374814869520dd067e187853d18e505fe1988fbd1f963f847e28fc11fa2103419d830d18a503d60468091012a07cc0bf8537005a173428281770b420b4c01e817302f604fc2c18085134e118c96684af11da1eb423386250c32095c0128ab309ae067c3a389a708ce118c3d68505010a08fc0f880f50326267c65640f58146175412887f101e909465ec80af15a508fe11f895b05be47fc0698111105a20bc884884704a22d7c58692431525094609e93c51a5d067e55987ad04e20944331819f074e0b7c8ff80d3022220b44179109108e2a0c9e28b6884af269c966846708c61eb40ea41f3812a0234048817303e64b34257853f056507ce0468091012a172c29b802d0b9a13441a5860b080e4e24261850505a600f40b9817b02ee04fc2c180850a220a7422191130c321ebc3e3877d03e6289427289dd01e107ce3d7833104ae0b7c5b081f313f2495c1dc425784ae33b42da810b19121ddc66d425784ae0fb408593fb0afd15661a5832482ff03742e6809502e60d2c57e817f0aed14de0b9853689eb15642f183f509ea42848098fd5204241822f1d0b120463f6c86b90690cda40822f0c5db2162408c7ed90d70d2a41a22edc64307ea428480982e320c1155e61f82e50aad0436206810d168917662d2817e8a6f14dc0bf814e8bab3cdc3cd8f288b9b172c04a851e8b9702542cd45c983ca0004121446f933e2e121e5c2df11ee15921bdc34b0b420dec0b78147138645ea0c6c2d3031a44ca06ec34b0b32046406e8cd301ba0f2c362813f15a6039607288cb11a24424427846e844b04642848cd2821b332456a810d19a903761e580dd027e089408c831b07da0f246008d2b0fee34b21e5c5bd0796160c362813f0b922d2454b8b5116ba07ac15f45c981ba160c1ba85c784ae2d0a2dec34b0b3116e61a5817308c615da0bfc34b259a05fa1e5c583069611ec3e8829081bb160c1a5847b00160a441e5800b069611ec09f80dd15fe33d41f683c91a6630042cc8d1e81bb0f2c1a5847b19de0d2c23d83cb0b720c9416983fb0792037408c45b987960d2c23d813f15f10f2e09f85b907961fb456983fb06960f5c1928cd305a6300408c43cb8b72002c1a5813f064a0b4c2de83cb07da046457d8c011a5d16f60058cf08b73002c1a5847b0b67160c14845ad88c614322d0c52f09fd166e0b9834b142e0c922ccc2d3064916462268b9c8aff34ac6908ae70eee32822bec23101822b3a2bcc339086115c632780b50f51155e2ab8cda8ab343bc1fa90da8aaf060c08c4545a10a421c1f990808a4b029485f90bb07fe4312052c0a5219e0fd487040a587e610cc86b409f814a027a0a7c14f013d01e603c809e80cf019c04f45238bb2027a28ed16f013d146e2cd809e8a23507c04f44a7894e027a084c109013d141e322809e89ff48c404f44fd8a22027a27cc5b3013d1396272809e89d348bc04f44df8aae027a108c211013d134e28e809e893313fc04f44818a4a027a1adc35b013d098e131809e882f105c04f4225844a027a13ac275013d06b60d6809e818b031404f447b8b22027a15ac2b5013d0b2e165809e856f0adc04f447192b2027a235c995013d119e49c809e88bb29ec04f442d915e027a20cc783013d0f9690d809e87bf48dc04f43d5a57e027a1dcd33f013d0ed64b3809e876735f404f43af9926027a1c6cc0d013d0dee4e7809e86eb1a2c04f4363a86a027a1acd269013d0d4e984809e85570aac04f434f8fc6027a1a5c5f3013d0ce62fa809e865f17dc04f43278a36027a192c609013d0c5e303809e860f181404f43018b9a027a16ac5cb013d0b4e2e4809e859f420405d8ece859b10140df42c78dd6027a15ec4c30a990ace30c84428257027c2f9812b03a90a9600b81d485470ce47f2429980ea48d2148c1611685064624c819084d3010c932423d813e16841ad423b93fa027a118c6af00021a9a00bc405002d05c6198817114d5089e3af8d58842f3b3c209908483d31cfc23e41e180f60d2a052c0a5013a20a20e0c2eb296106d6a4c93c4831711340da414f8a6e1912095c3e1260e45b42a28709145903be1728c4e81d306340c5802c807b03a4077852317ce03bc01e8a5102d217cc4f0941f09f2273c47692cd02564fac4c49237080e053c26183490a21053e47689cf09f24a0c0f040e982d2294401e80ef0a4603a40bd8a47038104ce86590dd07ea43c2074c0e901de181c09f803d14a205a40f48133029e2f9c0e084af0ef20d8c98381d483832f9c314857b0ef207020a7c34f265d04ce2f9816902fa04cc10b8645032216942d3814e842f23b453e84ae826705a40778a51026603042bd41e997ce00f452881e881d304fc5f3803d14a2))))) (q (q (q (ReplayFast.packedGroup 6 0x115446381f281ab000c031817b20b605cc7fa833f20e237fc6fe800d01f203ac047906107ea0434834408f862e023a031c00d062e000c07c80eb02e605ec0bb855d00c637f47e28ff520b637fc08a80d5007a043483483f50f3641842ec856f16710356243849120c241a4334806b022d018e00681730aba018c06a8487202601b433a92b908a90356006817300c6376c0bd90091bba0c5c07c80eb007a043481183f50f362e1c80987ad011f17642b74063838e03e40bb80eb02e605ec2c1855d00d2023c01e80f5022a018c0ab884310e2043406c912f165603540c340d9a25e03640c3cf8d23823eba09bc5ef031503d67e880f5021b1abc25a857110c503d67ed863f0f360b8a047c069038e003407c817302f605dc2ae84870922053c517809900c63f447ea8fdb0cea11548c291c080c70104472400d800603e40b9817b02ee160c2ae80dd01ea166c00690e320ca3f5c80e89eb021a190c03494b5096604da006c59b01ea037400180f902e605dc2c1855d001a018c0478fdf204e43d40348643096204da047c55d0b0605dc0b980f90006037407a859b001a018c337808f1f7a40940ee80410c8612c427784291eb222d40788701053e07e2047c55d0b0604fc0bb817301f2000c06e80f50b360034031808f00d219bc0e384ad096612c48ac93cb1fba3ec404c8041022a0abc07dc7e510d607fa047c55d0b0605dc0b980f90006037407a859b001a018c034808f030e04641698afd046e16e407d41878cde0abc27781ff11be0e5209bc041022a470c21440639f8a3fd4835906d0082045432184b10d6a10a445a88b922d620f448d89191226055c364806300d63dd409b80f10cca0a7c37987e9284500362cd809301ea037400180f901d605dc09f8085066e00347e2906b20da010432184b10d6a10a445c891911ba46f4364839504c213bc02c817f2922138c17c8f1c801b03d40b9817b001a42d419d9026801b05ec0b980030b3603d406e80f902ee160c0c384ef03e252d4271800c83e313ac23180fa830f077419d8fd1030e42ca0eecfbd204a061e020864309621404214416b9cc20cec19e902a826f41a42319060821b41948728fd7203a27ac7d380690cde0454157891d02ad03d60b985ad01d603d42ac82d5083d03d606e8173001603d416984e907a61d9c13c40f581ea037409f93cb001903d600580dd01f203ac0b9858301ea112437c84a909d2173c08c84b305463e9c2588fb081f73dd47a48fa71f623ebc02084b10cd6266a04fc63f05c5000e0bb80eb02e605ec0398ae3007a000c04f850d091216841a580fb001615cc3b5839b08f61eac8a0874881f740d41a5832517ce0b548a082a4813f01cc0758003206a1a0c0bb817315c600f42d0817b062e124414089df228609cc8a080250549000e0bb817301d62b8c0b5803d145e026423a833701f205ec2ae80031fbe42d48138041022a027c243857b21b61a1c03580fa813f157406e90e521ea190c2588429116a20f40ab80631f66027c09b400382e603ac571803d000612243ba817301d62b8c01e8003090e12040bb817301d62b8c0b5803d145e000c24380dd04ba1a2424485a102f61dc40e5810d0f72013416d86ed0cc104360b980eb15c60d440018569007a121c06e817702d628bc94083fd08ea0d2c0c68137021a165c1924137813a00362598118800705cc0758ae30da605dc0b5803d145e11d4049833700e603e42d0817b027e15742bd850723961d34925868706aa0d443b885270b2a16942d3810d001a000c8508fd100d619b4095c115022f44ec22a410d84b229148df82d8801b096416090010aca4acc22885a30dda40a2001c25907820264039800300c601ac7cd82c1210a159495984510b4604da001c33701f63f543368455118623148b588671082055c0068003022e04347e0864b252610ac25685bb02563f842a191eb11c2195438382131fb904ae7e08717061a0cc40ee8261019a1074787410d937e1e2c1478fdb1fc21e643e3820681f7010408a8157107e210441b87e5118a30e430a81c508aa41043c590dc81f303ac0b9817b02ee157484e900d1fa60454086812b15c600f407d90bb01f201ac86481570cda2104462845481f304ac075925501f103ee0b980eb02562b8c01e858301f6122424382a3030e42fc7968107210104ae0b980eb02f6427408681771fa6403408a855d20ba01a40ab8843108221c44628bc508c64034034855d0af642ec33a845509690436806833706762b8c82e40fb9c8a05dc7e98173201a05ec84e8e4101d6157407d8317090e00f42ec89270ade417480d90cc81f703e40b9900d1f2a018c0bd909d01d605dc09f80dd217e043407d8f2c821b432486380751c8a3f4c8068e410aba01140bf91a5012e431431d8665021a43342b489f10256408482e412ba502249c1aa835102d609f4520410d8f2608a44fb40f982e640347ca817b213a03ac09f858301f2011409580dd218e07c48d290c50c7604342ac4229908607ce48a9422821b0214169879b05c64174493904f21020b4408641f182e61432095c1771fa605cc806817b213a03ac2ae8db1217607c40b9857b0cfe0c5c0758ae3209e140c8e5812b210103e679680fb217e269c85d81771fa605cc806817b213a157407c9081209e07c634a905c833f070c085417f818e) (ReplayFast.packedGroup 6 0x4fc0bd806f0b06029ca5a8fa705620a44070844e80df0224169858302a206a41f2804911ce137432b82730176031c2788785039601bc09d86bd1f4e47fc016808d00e60bc416b840280df0cdc7eb808909ba3ccc01c804911ce08f426482d30b060f94042878701a601bc078914f225e058c16f8def208a03b42a387ea81db16bc2ee82910222484c41783fb07da211c56c8cf5272a2f72063c5310e12137a05dc2d3136e290c1798cd8811301244f4922708821ccc145400fa08a042c0078fce80a70bb45b080f8802735a473a80bb1c810026004801300a6104c871405380a6002423b90d08027002402984771dd50026029842f00a60f1c0048013142639e418b8307027e022411880c108ce07548b683df09aa22641c387f10491022632884c304620494312816b0049004e94d8f3880134a6c79c80090f3a39e4328867905f60c1c04487a1062e3bcc3c3817d0b06004c21e8121253d004e85990f70062031c824928b01ee0cdc0098fb0818f4f5c0819092802724b427c40099de6014c18390d9018e3f7494d8f3921f21e1c3288013117a0024824838d02a2157c812817521660c2c486813f01da41ac14b867d04461aaa009ce7b21b243e473c84c300260e342a681510f52157c0ba902480274a6c79c8f47002606140a880fd0af506167a3801325363ce486c90f90abe409407ed1b701ee3ec2063ce7b1cf2031a076c8991b321072063c30701130224076405380a6108420d93a9069619ec19a9295016e014c21081fd062e031c118851f0452139a063c0530cf60cd47d88e7b016e4ea41a581fd062e3bcc9d4834b0aba4a5405b88ed0cf639e401b80fd20d640948498323209208c428f864b0f0e08a406384fd0ade43e40e4818510d61c1443390f703b60c0c38a41fd842e0c940fe94d0842f10841cf8ef283fb0c041698da6818f004400d931b1566031a029c05321da431c10b805303fa39e49d480b700223d1c27e84c30a2508a61a58573094a09e405a81ca842f014c0fe82291cf2085c1cf851f2181085e4da834b042e134c0098011095e27bc30c843d0a9a12620fece851c9219440fe422980a63b7c77d86510cf608a4545844084530b4c3288d711cf24ea405b834b0022110c27e84c30649014e0298ef284270b4c26185de80a7014c109421789ee201a029c3b721c6014c4da8c1d09a23ec407b8f3880a70edc8718e7b1cf20d2c029820d0a5e16bc26182ff19fd014e4af88ed20d6091479c834b0aba39ec73c82d3098616bc2b7856b21f240941a181c910de21048dc80f71fba3ec402982b30669084e34683d0840f19dc35c81cb029e1be20ffc6770c9a466c03b827283f3085c84341f397a22fb43f68bee83e33ccc79683f31e61077684884332101059e4768166831719dc11841878c92119a0b5c7b90a9a1f1a0abc5ef07d6253c68540bda1b602f48644125824a07520a7c467056e473a095c2d522d9045e8488ecf082a4212086cb6105da0a4a035c06b214103e6167909081eb404c80683f5204503ae79684331e6d036606a851313690356004843d13d210fc30c8a8b072502fe2c194b480f317c403c8edd07e63b9205ec3f71de9023e1c494e280f317c4209844b217501de19c82b5059901ae85883f52139018e1a580bf0ada063201fc1190a1234aa007cb3d00ed00364e69012800705dc0b980eb000601b4288857b0a0e053c2d385a90a6a0034031800f00d6123451780dd00f241048308a011faa2b8c9258355007e0cdc8e5825904ee4adc86e4079a4b64ab405e807880d7003c006800302e603ac036803d15c64182007c063001a000c0b980eb00da144414e804902f605dc2c1800f1f8a023c26d92a322260cc47fa90691eea40c408a81c5007e0c2c44a886501b62c02007c06302e603ac001806d0a0e14d42d485a70af6144414e814f009205ec0bb855d13b601cc571924b06aa025c01683372396096404c92b7066203548118fdb208e01ac08a81c5007e003a06ac0d51f823f84186828481ab19a406a8fe9205200fc13b40d580d604aa031c17301d6000c0368063001a05cc075817b007a2b8c82d408f82e603ac001806d00c71234286400d81d6000c036817302f605dc0068063214101b602480750906025a031c04906961574031809714a601d414e911320263f5486b902f21b9018e2418a01202627947ea400d80060124075817302f605dc2ae844700da19d4288829d001a408c047848d08aa037446380632049023e80484470a2200f49519113124a0cc43d789aa801b000c33a806d009203ac0bb85830aba003419d808f08aa115c01e84db0d2a3d240708b02811f0cec95c400d800605cc2238511053a19d4036817b02ee1574858800d091a115406e88c72166018e48a863b08d100367e880492546444c81e90b706620bd2001c0eb02e605ec07c806301aa036400183f5001a0cec08690b0801b0434811400381b205ec0b9800300c603540b5800d01ea0cec6ee8ddb011e404a07ac0d902f605cc001806301aa05ac0068e311c5e023c85040d981aa018c00680f902e605ec0bb855d090e12440a78a2f01320364809833b214103660e3806d0cea115446188c7122a036419d9445204503667e89009008204543f240d5801a000c07c817302f615747fa905b01aa121c248906120d219a4035863f0f36)) (q (ReplayFast.packedGroup 6 0x52c0aa8a751941019673b8d6d082a396a023c2d3244204741a481790f5d010673a8e57082a35a201cc1510a4a00e4020813f032205ec035840d008e1ebc099879719d9011e0c8817b00d610340b980f50b062d0c0aa8c8902a6281c569823f022a02142828717008e336c4b7812d00ca33b41b883af112e226c67887e501b602ac4be4047832205ec035840d02e6160c11f804719da019623c80ea808f06440bd806b081a03d45a1815519121e1c1d78737106a33c4085830b008e0fac08840478322027c820821b172101060bb8190807306440bd806b02ee05440c8829300723f6c86b90c507b60f34023904708a621743808041044241a447d807080831c0482381c5218a01040c8829305de0a7c0328dfb058216dc2e8809b028201c60b9902280cb435c9649068808f43140208191285208b4023906905de0bc464f8097038e0a7c14185d100e216dc04d9023022a0cec07d405b8a6613fa01cc191052607f401c805b2082071444a885d00ca05cc80940658e0242ec0208191238241846fd82210b6e0bbc16085d10136050202dc03921760d940c88293285237bc116804700ca025c03880eb0bb500e60fe819105260fd4334805b05de0bc414f8173201a04540ee903f050650a464f85b720ba174401c809b019d07763cd88950c82219c489868e80b70fd40fe815103220a4c116822103ba016c82e41fd9fa60fd47ea41dd87ea19a41ed903f20ba207c8f641b596d22d0c3f88b6c81a70bc42b2832081470c9c2de409987ae33ba03ccef907ee437a036c49500f101561ef84710dcd00d61b28389070604fc5c8810b170a2a7c1e29126800b015401a80050f0e1a340368119027e02640ec905281332e4454f80d3173901b64938775128101560078ece809300d4007851f00a900d670d800f009200d402a84cf00120014268868d00da358c74a82130132538c52588a0813340dc14b826f16e501b60078049006a01542678009000a23b42688e1d20a6084c84c806d29c60a5c1358b7280db1e1c1818389121a41da02acecf076e421a024c049038611ac6944049801e1a340028049064e0e0c00fc01f17210126193813f121e0b4c3d6855901e629fc65e40358d1a0b3c193821e800b003c346811707260c9c0c8800500aa538c01a8389248a1eba01ac00f0d1a06441c9800506c6538c47c841e800b04fc81b800f0d1a045c1c983271d9e421401a806101162084433800504c203341708f22801f003c04a806c801f0124282820503ba003c001817b21220ffc842836108ca05cc051899f03fa32b2036c58300921414102806d03f60044049809910560a4a036c0490a0a05ec102808500da05cc0da82d5041a0b4c20f897109c106d6282813f160e2a7c1928339007e16fc6948baf156606d40578b7283f707ec102809700ea0a4a0fdc20500921414249800302e605ec4b9894103fa11ba024c17b20ee05cc0bb8049040a088c8438487000605447e5832108ea42448429081200218fc334879b044a1a1c0fd8913284507ee8b5886703f6225484b878b206d0896848866920a6508c7b388fa844701242469086809308148439091040a000c90f8293271201240a8817b1c36387483b908521260fac31d8173060e0c84800879b05c634ac82987af0d0e1452102c223030b06142ae901f02f605dc0b98fcb064219e4060879d055240dc19890770616042a0c2c491210e06142828205091e0a743288d9d001e144c8a3815102e60c82102c2050447000c0a84205807e08142448095210205ec83b84ad02e64004190811524820d5c84b42058a0a118c2a2418582ee3f2a00fc583027e042c5c28b07153e016400f812902a222a4289884729ca2e820aec3df0a3a08120a2c185028a0d2c0ae421788e62b4a0fec17b06bd047626185af05720472088c1111a59076e060818b08cd072633d8230838318ac6e141858696168421d815d80c605720b1c6c50a39044e1728c5081b3087c06c839282231fb4669408985aa02248b641019e7a204479840fd8d8a0392076d4a11f6d03ae3cd90d681a7170c0588521057d027e80990d72176027c83040bf81d63cca05dcda71055029e1a583188133000c10f408987460f5201fc03f00e7142408c403f8a0a00fc11282d50b060dd409f811916ae2b9c69783fb07920afc4228847221222a49e28101114a103c1b2855902a24e9c650839900e500fe08c8509044a34b401f8ca101120ebc25e40898a1202062d58d2c807f04fc2848ae7057e21148848d2d0fee00fc2c18b57274e1fb40a6800b1a5d01ce08c8509173901be1648cf0801f003c03a80031055003e04482d307ca0124007844d02ee34bc66987ed010234b45dc844300d31cbc26f400f82e614340a880890092003c2c1806909b616fc7d34069835219e487081771fae05ec2c186870ed201bc88680bf01323ccc01c878700d20fac4f58ca080d3427c808905f05c604540e3860f00d225aa037c08d0b0606a433f80490c32110c34386231f4e01bc26e807325f618bc4524073805a28948ff86e5074e235a037cfa7011a3f5c0d486870cfe021487188a505ae18bc0e082df045a4bec0d0904517522634137826704da042c1f3811306160c244178e2b1c5a202a007c151035205dc0bd800f018e01ba007c0492546444c198800e80df022416983e502ee) (q (ReplayFast.packedGroup 6 0x16bc17880b90519002618385830a3e02ac1788ab31a52002c00482b68173002c15a82b708724caa055c19109a2486203fc191099e01fc08b409f82f60124033838b05de15d408b40498092027c033838b070605ec131845f0a3e20ac30c801100b202e426780ab088502e66948ab305e203e204fc04900ce027c1c5821f04c6117c4158c1d0c320044221859129a246bc055c2b11a51027e90f80498716019c3ba800300160d2c04f82d30b060c940ba8179076a34a45598bb905e2016407c8049120a110c7e6880e813f147c06c40678f421e8c1c580670cf647bc1ef809280cf1e841c5806708ce1e8c023817502a234a41a980d2813753241a08d2e8127024c04cc3391a51024e03387dd1a5101861e4809880ab0ce449940338ade32f2012cbfd05ce33c2011cd2f0fe2334a003c31b15a9000602a80070f2e1e443cd8365000214bc10687bb0f0e160c13a802321e243cc0128555028e070401940258f0e008c2c1865b002e033a011c2750a260dec24581da8003015400387970f221e6c3c3836500c21db40118017004a00041b287870f361e5c00380550f2201843b68023004a160c1a5933d0dea1eec8788c4500660b4c01f831721c100ce73a834b064a000c77881910ade07842ad815901ee1752012c405002e2f9c16a89fb08e2000c87880330cba091c16182428047001c02a87870f361e443cb80610eda008c2c182d50f0e03c44528faf13f6027c01286d701170bb45b08f8080471e6c3cb87870f22001c02a806106ca1e1c045889d22e6186c9fe80f100460562045c583015501861a587dd21e643ec3278061029e1d02030c2070111015602a80070f221e1c1b2806119e206e4644813f06d2160c5698b910216000c0da873d04e2147466d86550e56026c60f808b17b2490c42291090821022e36b82eb03be108c287406180aa001c1a5878719e206e409f803d0b062b4c10881b50232334c1fd89cb01ca058c0854055800e0d2c3c38365081a0dac3f8836d027e06e45d78cb102162bec16a803d02d2160c17b851d064a0c9c7ff81b50d8a141408c890918a1001e003805500c20dac6b74061800e01540dc87871912338c1b48583021606d447c896919b5015600381b905aa1e5c3c8878706ca04fc2c18151036a01543f883fb15a60184045810b12de2e4466d839910a621544238815051204645598bd919a64d5c2c0844707d6025411d408b8f720bdc93d851d07ba02e41a38cdb027252140a58fff1a9605f2030c09b183d01563c3813f000e160c0da815103721e441b28afb19e21034205840906da2ebc08582f724f609c41ee8d3d0a525214196814b0652077c7ff817d006f0bb40074007800e0ce43dd87970f221e6c3c38365027e024c14f82b7267a101437a851b282219fc8788e7f03a23d740ed809504223bdc01f8055092e481c08c8c63090a43dc86590dd096e00dc0308f3b0116033413e882304c2425c44382e881270ce404980db0fba0224879864d040d036e2c18787297e027c067c0f1167d027e16a8679039a1bf41a74093813e160c049409f86721eec3c390f31cea43c4a5f9411188e1c2423e9007041a051c3c08427064a1a141d683a30656027c19382bd0071027e09f8787023216d405885d5019a0a0c0ef80592121024e3c3809301e2008c07640938f0e52fca08867903961c24055400786721e5c3cd878706b224cc2c180070126027c0678f1f21e1033e4e180ab81e2008c7da409f827e0ce41ac82ab05da2d84848800f0182084407880cd2431024e19c893306b21dbc4c8800708021e5c3cd878706ca024c1308471000243c432d865d0dda4314823853b083e09a45338c1d0071000600081ba8127024c000864f0155024e878865b0cba00cc64a8299012a00e2019c2f10aca4242003c583067224cc1ac876f08020cdc3dd87970f361e1c1b281ed05ee171c09f8151000e00cc04f899101724c4c65e80cf21e231140c8803901260254178856503f5033e000864f07960bc484b409f813e2e44130830306ca0dbc44b886703be462c44e8c45063d027e1768b612122227484b403385ee10040f6833912661bbc3c8879b0f0e0d94206831b081610243fb82650a8214a4a42814b1a9e3ffc0fb8c4f065a096c1ec8bfa800f05442c18787080207b42e3833912661bbc1ac879706ca14ec0a3809f000e1fdc20f8c4f06f2096c5fd400786060cdc3cd878703760de41b782ed16c2225c44d800f21223f2c41b88251d9e0304019808b000e04d204fc7bb0dea02e404f81e901570bc42b29096813f1dbc37a8991040207a40f281710b91026e1fc8cd2812f1ee452c895107be01c6261803a80d70e4c18b8191071a0b1c52c8535008e1eb403583df0cb60092035c0470f5a06441c9838d14b209140208307080e07541ea82b706222d841768116808f05d42bd403b9b72196c2d7854d12a9002601c839309860b4c02080650b5e133c00481510e1e011c86b83eb007601ac3d7865b0a8e255201dc5af0e1e00ec0b5815c807707bc01d90f080d71e7c1ef90f10f860e2c5cf404782a20b4c1c9803909a2010402384c300ca16bc387874d0a4e133c00484ad0a0a01ac1f585e71dca3cc42b088ef102e040c07b81171f3600ac07893c9099a4cf429c851702d615348208d2903aa08ac3d7406b99a62e745ab83ed1612) (ReplayFast.packedGroup 6 0xadc15a80b50f5e10d418e4071806e01c49d480c103164efc07d4099803e0b4c10583750132133c261816a81330b4c04c8275006d026604c827500e24ea403b80fa80e3007c0c88053080a10c201bc01f243e00e40bd8037037e51941f28571056a42b45b0800e806f10145b0803680234ea4038814f00220adc07dcb6105da0a52008c01f0f760b4c3288f471f0a01dc4aa801116c20bb49da929f03f101c606080b50cf24b641d78009056a2d8417684b90529010600f82d30072013c020807081f326dc0c340f58f3a0302076c01f05a6235c158872f035a2ee423d83a90daa013c00484c51c1619e408740e7803e166206dc01f0421033e60e90ce81274b64049405d86fe0172065c68d0a4902ae24985248107192c041409f8312032a04cc20d08b5022e16a8b8e810f0b5445d407f8e1603fa034c2d309cd017616a839880530fa412640278ece1a1401c401f865e0ce400f81b5003e0d2c09f8151065e0ce42ee829103862d5c5b68b431526042c3d983ef03020f24013811915662c3405680af0052211442588471032459443c88a924b204a4583830516620e841cb824b049e2d7c58b85290402036c03f83eb0ac619c42b090610e420172014c32f003e0ce4148802702322acc58681c3021604fc549859d29ca0df45af812700d1009e197801f06722db43d982910386042c1a5813f15262d0c5ab81510bba02c415f802710962d7c46780870561009e0c08529004e066200fc0ab0696054419c809902b60cbc45293dd10a6211c04f80f1027e0c1c0678c41057e046400f80290d361a9422f80e7186a022c17282390409039e22682ac8117022c04c8c3502220b9455982ed03f100a619c809903cd007e183809f0132007c183832f114a03c41a5813f06721eb43d781e701ce03b401492e9197a0ccc04a8973003a1a4c0be40eda556175a073c1730a31033e19c8099065e229437f80f11f6502ae1a58151067202640ad832f114a4f7442c893d10ae205c42988470116334c08d80ab1721027e0458099013e1d44626409f86960cbc0458099114a4f1442b881711020ce40ad815103aa027c37883f90bda25143a7811915662fe2045c3390132056c09f832f0bba18840d78853108e022c06780e715f6355415f87f702322acc6ab40cf867204fc57d80cf01cf0ce467840cf819e022c197834b067202640ad85dd0c4206bc4298931108e03c40a8859d057e0f2408c825518a2355c3d885c520e6445c054812701ae0c0c1508baf18d632c409d80e70981035e6ab810b07120f645d78a7903be0dcc13d87c50535033e045832f067202640ad85dd0c4206bc429884701ae2acc1f8408b865e0ce404c862101e2022a04cc3390132033c69740db812a0d2c2cf8593064e066c0ce8332819f038409f8339013233c457d83ed07924edc600885310ae442408c8847102e229c06d802517fa02bc9218137019e34f206dc339027e2bec1298ab31aae445c83980a901b603b45248bae81db094c19c834b027e2bec67883c902a2042c5d78c6b02520bac0678cb1093a1bbc21240db869604fc19c8afb1566355c83980a9222e075467883c902a20b7c2068107175e0e2c8918c6b019e0fac03f8307213d035e09f833915b2335c2c98ab3117603f466640cf864e1b3a04cc34b027e054404c809f15ce334c3f68d2d0386042c6878ca1019e53941448d21072e0462067c099013e0d2c0a88cd30fda34b40e1810b1a1e32841c183fb065e164c422910927ba0e642df40b98d32035a04fc33927c1026609f83390b2602e404c81d5013e2acc45d86c50232039457b87f115a5027e04c80e107f65004429884710ae205c42a8815019e04fc2ee8565013e00fc08c82bb123d027e193809f1721026607083fb2802214c4238857102e215440a80cf2212229c41880990aca0bc41a5859f03424fc408c8327094e40dc1a5833901da2e440d080db24b103b60e18d2881b7068409f810b06160df454f409981c20feca008853108e215c40b8855102a033c1a5813f02a20cbc2ee85930132070c5598a0d1a9a22ec36b810b02321a64456828901ae1f4c4498ad2819f0d2c0a885dd07d6113424e84fb0fa6033a06cc2f10aca034c00792d9022d02e61fd940110b224f442a881510ae205c429884701c20d2c0a885dd01561f4c05c83eb089a13ec067c58d0ac102e61fd80e12802214c4238857102e216449e80ab0fa61bbc183834b02a20ce404a80b903aa027c67680cf01b20dfc1c28c890362042a06cc001027e0cbc07690af1db23f3401f81051566187a067c34b027e2b4c18386ef017233b404a832f0672164c3bf850b138e0dfc6a8877b0b1647545ec862b1ffe1f1c143924302de1b9c7e6900b0766336a04fc7f1013d02e604a834b06720e2c3528d430936271c0148b8901e62efc55c409f827e0ce40ea8af707920afc08c8ab3013d02ae183834b027e054419c85dd093a22b43eb874d0e9e04646a181d515ee33b455983c9013f1b3c5fc92431a7101fe1a5806780120a9a032c01f0f5900ce019819080574e9c0aa885710aa379c40b88150b1a00ac2b386ef0e9a119a027c0090f5d01262a48444803f0e2c1c18389003d00d601a81188013019c024800902f60e4a004c04900ce027c0bd8191008201941c583170b060c1c09f8009009e147c261807f099a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc38b80090ae2016c0be814b251200844db80c3144a1bfc03e816505d6097c37d8295069a0f9c0e993a3021601840378853081a0c540b4402185a64a240a580110b060a4409f80a9020a1414005855d01b6019c07d92cb02da1d2c16f81f5089d003e020802701b603d439b82d30b0604fc29d8011001615740338009095a05dc0b9802100b6250c25d846d0106192c02188bf00ae3d4c130803701a6085c0468091047202bc016800f0202027420685c103490106008802701b600242b8802901ea1cdc16981050986133c48285510a8e04cc0a983b107520eec9cb83d51a5208bc14d8239002204fc1d883d5042e0b4c2c1800b0aba036c033800902fa35a4896804107d607cc0578116808336b407b8d8680531eec17d869b1a51009e008800b0aba036c033800905a6041402780390f5a1ccc39b85510876151c013804102fa1eec0268233048634a2013c2d3020a036c005855d00ce00e448280db05a60414005855d00ce00e426784c3009e160c0088117004e04cc9e180e91b6602342df40278022002c2ae80db00ce1eec1d583bd009a396c4cc8e7b05360fac13781f2802304fc2c180ed1566070c3dc82d30016157406d8067001204140d0804701b2009c0bb804100221a6c4c983a50752068c04b817101f609440578fff02aa00a457340278016157406d80671566011c06c81c3021604fc0768bb9001205f404884430072009c11c81550309011e005855d156606840e1810b027e160c07687b905a6036c0338105029605bc0b980410022009c0aa804715ce2a4c57683eb0bce0fb404d852910bd011e28280af008e34840fa8b5e808f002c097896f1e1e3f2c38b93e307bd009e005855d00ce336c6698ad307d604bc7ea400b80d6054400580a30386105c02380db001204fc0258cdb0b06000c013817d0296042c6788ad31686189ca644027827e01ac02380db0012028c5dc8151082e070c3dc82d5004d012e09f80a3008e2acc0358151082e070c045804b05ce01440858aa929ca211488493b70b0602b2025c13f011601ac02380db01462acc0a884170386002c2c1803d0051009e1a2816f028e029c2d2813b09da012c03486d509e223cc3fa802680532b4408581130f6600a454980d7137100a608d8b5f161a00a4598411ba76e04dc42980af108e53945f8411395f62ff45b680af026d035e9db910b0251022e0518047156601ac06d8151082e070c005810b15ce34bc6908beb0f6600a401e8ca0808f035c09f8047011601ac051814f0a3e054420b81c30016042c5738d2f1a422fac3d98029173a058c65040d78116011c09f82dd00d6028c0a7851f0a0a054420b81c30016042c2c18119004a0fbc06b82e7015a300455440d78f660aec2308b5f15262c340148b0702c62cc2012cafb004a2db407089d4811701ac05181c302160464669808b17b2021c362813f15a60f3c0ad408b80d60544051808b018b04fc569408b8386042c08c80b3082e336c0058cf119a6066442291090aa6160c5a1404780d60544051814f0a3e021c36b82cb1a9a022c51884590ece011c32c40a380d60544005813f042e160c14880030146036c004803d018a334c6778cf10b8204f4429884720e6445c0548251024e05f469480d701e21bfc08d8fb281af23f4175810b125653940a28218818b01ac0a8800b097e01ac0a880a301b600f4005816905a6041428280090006160c148813f042e4edc07088532212211c45380c50fda044c06b8bfb05ce02bc4bb40d7801634a4169810501ae4494085411380d60544005813f042e000c05180db001200f40b4858305224edc06287ed01c203c437f8c4f02623eca06bc00b01b600f40b4813f042e34a400482d306ce04a4a7282df022634ec51082030a5e283c36c813509b20d746d240c5a212229c4298931108e01840058d5720e6171488b93950152049c5fe80d702fa0c0c0948c6b05be24ac0a240a3823201ac0a8800b0b060a4409f821700c203fc1f68c01097d01ae0bc806b027e001a035c179029a01ac0c380a280d701ac051c5830b8d01ae0518d5319da018469581d517ce32b4a5588532212211c453800320e6445c9ca80a9024e2fe45d5806b05be162464382a480d7075406281db17ce32b41f48129081e31ec1b288fd2246077c0be883904860854035417982a2160c6958ced16d20fb40c38ab30146064c5fc8137015e05e20c3cced1a564edc429884702320afc0bcc13f15ed05d60589481057d05ae995816a80f301e48664171841e3a620b5c317020d009e00480270f5905a665787ed1961044e08987ed01dd02de03680b7043d058e352838113bd056e0f58e5082ab0b9c0d04123835215ec0a8407f824609f201dc01b0f5e05f403f803b0f1e128c083403b877218bc9898ab8803f007c01d4097803e025a092c01f0249054e00f818c829f007c23d4149803e06fa0a3c01f0ae5050600f835a8277007c0a44139803e09fa09ac01f145104ce00f8c0e825b007c2a6411d803e4782087c01f021d045e00f8d8a822b007c9b74111803e109a083c01f0b5d041600f832482070fb41e28c01173903fe08c85c301622d0c01f8cd30b8203fc67883fb1802272c0cf806081ff12842f7800b075e05446448d0b02ae215c2c38d9081fb0fac0154049803e012205cc2cb1a9a021c36b80b8816b) (q (ReplayFast.packedGroup 6 0x21c362800c801f038400780050326002c2f5813f007e226467683ed123d003e0028193001233b45fc83ed015e036c09b400d81ca0462004c13f15ee00162c18005001204fc07f8ad2800b00440028d2f002200342c18b56801b004400780150386042c004800d020a147c0058d0f0172328200ac00f0386042c00a8011001200fc005855d02aa2fac059858316ae25dc52788a5194204fc57382bf108a040c884805c802b002408c40118012046409f800f0386042c1e28009001a041428f8005007e002c2c18011002a02e404386c502b626e457d8d0f152500562ae8025057605540d087b308c22a4c2968b5e8023160c00781c302160f140028009007e002c2ae82b1135a1b1401282bb02aa056c2308a92801f00240028119089e003c09f8217057e211488493b70b65003e002800f027e085a007c0090232001422780b119de41cc422910919e2154c2d9400d85aa0014106821d0012046401f85b10602085c0058529089e179c0078183084200343528d28801f1284058818112ba0efc3d987b111a233d442782be801b0c5c005855d043e02ac032807519790016007800b0aba005465e8075002200144a0800d0b0e006c15a93770f3e047a00dc00f001615741ce88a5001e002c2ae8015197a01d45c48941001a161c004803f1f4e3ebc7ba8ea908fe07647ca4015801e00440028d4300190046005855d03ae03cc2334005875e0164006858700220ad41778005212100461d7805900161574007839d0c32479c00882ef00410046007800b0aba186465b807523ce25040068587001200fc09f8da729a211fc0088e751c8235a40ec8dfc8023003c005855d0c32479c65b8075001204fc6d3803f29a2186c004800b0aba186465b801b095601d400e91e70a4625041ce800d0b0e1eec491803b020e1e7c05a932a801f160c09f800f056e1d3415a800d0b0e0ebc004803f001600440c8808502f602543d780590e5a1cd408c80df02ea224a008c3af001a003c15a865b26ee01642c387af001200d2007c13f0b0603c40078141001a161c1d787bb0012002c2ae8027086e064421a801127a6369c70680c902da02844528049025a00a40be9377011d00460068587075e160c013819101e2003c106800924320bb417789ad26ee22942a38f9b1b663ebc7548f09023a00c449d8fb0801f00342c387bb0012002c2ae800f00220644016818901a24b049fe8a5f0d7e111400a816a805b003c0068587002206441b180f1114a00a67cd8faf1eca37947544011801e00341d78011004f03c404a82ef00b200862018f808023002c2ae80d125824ff435f8317013e0484a13932a801f00342c3800912e205ec084400d801200fc005855d0a3e019c013814101aa01b40658119010a132c85f81830aad002601480db0b0600840138a5f239e004445280f1001a003c005855d00ce00247c6840d1f020bb401687ad0f520f540d289f30e920eb40b7898a805b036c2c18021004e03c4452800d00123e342068f8105da36cc0148a5f239e1eec00782d30016157432487db23d20454995895500fe494a014c583001a0b4c082800b0aba036c03380090042009c233811101e222943ad87611f1a10347c082ed05de03e452181e30ae20c4426880388043003400880db001612fc1f5800b0aba036c0338011001e087400680092142103484282d302c2163c0b48e571cb617ac0828505276e038442b8f9b102e03c426682c1058a13ec113849f0a72041a006c00d19a6036c0058cf100521bbc2c18b4301c200842a940298022003c006821d19de33c4005855d01b6019c66983eb1caa14a42f390db0fa61f542b088eb11e232a442d84f327ba16ca006c00f0016157406d806700120ebc0138cdb19a6322460f83eb0b1e038c7cd90a1168606cc295800c804f0ebc005855d00ce002415a82b7077215c402782410071003e00882d3020a141406d80090b06009c2b88029001e0ebc03b88a500162d0c66988130bd603f2007c029004e036c0048571001e1ea433c86ab0e9a0b4c2c1813f00220414282800b042e0a4466985eb07d603846788cef00c2154c1fc85c510a6215c60f8847102e065c24e84fb01520944377849f05d626dc9a7810e8053036c00480270ae2160c0088029114a0ad414880e1097d00a601380db0012003c3d486790ae20b4c2c1813f00220414282800b0aba00a4377802d042e0a4425f80610bd60fb40d783eb10a6215c423881709f616149ab81950342049c4db80c7039500b606d8009004e15c42c1800b0aba01dc07c80f105da05547c04029804e036c0048571001e1ea433c86ab0e9a0b4c2c18011020a1414005855d00ce00a41d78077102603c40168b57186a30bc12d810b0fde0682016c00b07d6179c7d18fa1005607fc5b587c31f3d00a60058291097e17ac1f681af004323a424e400f804e04fc008800b0aba036c033872501ea0104007809300f21a6c17984a5004201a40b886b91486119c05e82170fa602bc5fe4021801e036c004800b05a61574033802701ea00442b880290082024c34d82f3094a00b40be805b00f21cdc2c1802125120ebc15b816d00fa2294085805f10260d9c19e8cd307d63dc2016c54b02de041c2368d6907ee395a010c0110b060a4409f8217004e010406d800f01261a6c179800b0aba019c07a80790e4a) (ReplayFast.packedGroup 5 0x5455980190fe22ff200cc0070016002400983ed0792300408c8ab301b600541698105276e214c42381db002202640388bf10006539400bc0530032042a00ac3ed0016002405782e7026d004e00a80db0016002408c80e500261b14377801718020f0c0958060802f0f9c1fd811119e10056004844d002a05441f580171912007c00d801d019d007e00380050392062c06081b721be1d3c678401d800e0014004851f05a6005c64483eb002a0d2400d8c1d0072395c86b8b9106fe03ac3ca84c3003e429200dc005001203840ac837f1721005e0028009089a03840ab858d1589005600383490012113407085ef007a3224a558857102e005428f82d3002e336c2978145014e1444223807b09f6127c6d98106802f00140038009002a147c005803d191252ac429884701c2069c3bb924302162f645c88385224a03c40ac8ab302490056002800b001200f464494ab10a6211c22680e1034e03742898cdb0eee490c7d3810b17b203c41ec8ac31721004e005800901c217bc4d288ad071e274446d4011800e2acc00b400f800e0b4c0a484cf098a003c0018191002615ba007c007029215e401c400b818a0014000800907da4edc3f89109114e496400889b9027e003c57d800b08b90046002800107da00249db9109114e496442b88810fe2038409f800f15f62aa40058ab3010e10b403981190dae1b742a78ab5072204e4993888302a10026004813f15cd003e00385b4801b001c2a0400b87c60f8455440098012036c66980050002002c1f68beb02320b9c94e40098016063c00780110a3e003496584c709a20014003851f05a60d24011800903b601c41058089000600ca006c011001e002c00680af17d5003600280070a3e0b4c00a8023001a002200bc09908310056002800700063a64011800903b6022404c8f3702ba0822008c00f0016063c008801509c64b2c0bf8045016d005606681bd000e07c40e480be80230414169820d01a9003e0058005001e041428f84cf00121b5436d8023000e076c03885d3002e0432007c2d305aa1ba2005ccd307da0f2400582bf108e22a4002800100460024207847105ca101461a400b82322acc004c081000f1e1c002c13f000a00240ea8007001e160c2e3800b023200444d28c010dde01546124011827e0014004800707920f5c679400b85a6002c28281048017003c00480050b06171c070813f0016179c00381d501b60fac0158cad00aa0d643b786ef093a107c46a88db06fe211c42d93b7170606ac6798c2102964e544c8820117b60bf4459400f800a34aa004c0050b0600245b4400d813210640384009800a34ac004800f1566))) (q (ReplayFast.packedGroup 3 0x54487490cf0e9e1d4c1f58b5d036e2caa009c007001e0724060800b024605cc003800f001607240368f471f0a3f34a68400f8002160c09f80e7005e003c2898b431526046415f80b10b86212c79988cf01762d5c05283be801f0004073802f027e160c5af8a93023202c40c1831280170004005400d800e00042e3400b889a2d5a004c1b50003001c002800b0012004c1f683c91802046416993b72212229c42b881710a6211c07080db020a0d2400a8019000207543fb840f17f60b7c07781bb080a0ee489282b702ce003c377810b09b21274a728151001a018c2884019800a004c005800907da0f24600811901b6) (q (ReplayFast.packedGroup 2 0xf245ab8119057e056c42586c51062021c28e808907be04ac586810b069e23340a1867f162e073c5af400380060c9c00740038002001c00282d30012002c0af81db156602640088b0d16be01c40a18003002d00260038008801f0004003814f0b8d002e2c18007000a0004007818b018207240058013071a) (ReplayFast.packedGroup 0 0xb0600045a18001000604fc5494003800a0004004800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35433 : (runProg 6 (evenMask 217) (s35433,get4 s35433 0) p35433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7336 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z967,(R Z4531 u96 96),Z967,Z967⟩,⟨(R u93 Z1592 93),Z5516,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u64 Z2449 64),Z6428,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3540,(R (R Z7645 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1131,(R (R Z4720 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1847,Z5650,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3759,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1304,(R Z5195 u20 20),Z1304,Z1304⟩,⟨Z2002,(R (R Z5779 u56 56) u120 120),Z2002,Z2002⟩,⟨(R (R Z2838 u103 103) u120 120),Z6878,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4247,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1448,(R (R Z5355 u20 20) u103 103),Z1448,Z1448⟩,⟨(R u45 Z2297 45),Z6055,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3049,(R (R Z7111 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z7373,(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4576 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1712,(R Z5539 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6478,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R (R Z7698 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1149,Z5090,Z1149,Z1149⟩,⟨(R u45 Z1873 45),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2669,Z6736,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z447 65),Z3833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5242,Z1347,Z1347⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2966,Z6974,Z2966,Z2966⟩⟩,⟨⟨(R u80 Z712 80),(R Z4339 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,Z7141,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R (R Z7532 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1038,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1038,Z1038⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3642,Z7743,Z291⟩,⟨Z1180,(R Z5130 u103 103),Z1180,Z1180⟩,⟨Z1950,(R Z5718 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3889,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1374,(R Z5263 u96 96),Z1374,Z1374⟩,⟨(R Z2158 u44 44),(R (R Z5853 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2993,Z7041,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4427 u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1499 93),Z5434,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6186,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7208 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R Z7598 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4694 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1813 u103 103),(R (R (R Z5604 u56 56) u96 96) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6586,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),Z3707,(R (R Z7797 u44 44) u108 108),(R u8 Z309 8)⟩,⟨Z1203,(R (R Z5161 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1972,(R Z5738 u96 96),Z1972,Z1972⟩,⟨Z2780,Z6845,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z544 76),Z4187,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1411,Z5295,Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z5980,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3030,Z7084,Z3030,Z3030⟩⟩,⟨⟨Z921,(R (R Z4498 u56 56) u120 120),Z921,Z921⟩,⟨(R u93 Z1535 93),(R Z5473 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6280,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3260 u128 128),(R (R Z7275 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R (R Z7346 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z972,(R (R (R Z4538 u56 56) u96 96) u120 120),Z972,Z972⟩,⟨(R u64 Z1613 64),Z5527,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6444,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z154 8),Z3564,Z7662,(R u8 Z154 8)⟩,⟨Z1136,Z4731,Z1136,Z1136⟩,⟨Z1854,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3764,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1315,(R Z5211 u96 96),Z1315,Z1315⟩,⟨(R u8 Z2034 8),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2921 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4266 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1455 76),(R Z5362 u20 20),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3053 64),Z7119,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R (R Z7380 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1025,Z4603,Z1025,Z1025⟩,⟨Z1735,(R (R Z5547 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3615,Z7707,Z247⟩,⟨Z1160,(R (R Z5098 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u109 Z1917 109),(R (R Z5698 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u120 120),(R (R Z6741 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1353,(R Z5247 u96 96),Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z5829 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,(R (R Z6985 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4355 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5411 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7147,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R (R Z7547 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1042,Z4656,Z1042,Z1042⟩,⟨Z1770,Z5579,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3651,(R (R Z7750 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1186,(R Z5139 u96 96),Z1186,Z1186⟩,⟨Z1956,(R Z5722 u96 96),Z1956,Z1956⟩,⟨(R Z2755 u56 56),Z6815,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z510,Z4142,Z510,Z510⟩,⟨Z1383,(R Z5267 u96 96),Z1383,Z1383⟩,⟨Z2171,(R (R Z5863 u56 56) u120 120),Z2171,Z2171⟩,⟨Z2997,(R (R Z7046 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5445,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),Z7229,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R (R Z7612 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1108,Z4703,Z1108,Z1108⟩,⟨Z1818,(R (R Z5621 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3716,(R (R Z7801 u44 44) u108 108),Z343⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5169 u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1976,(R Z5744 u96 96),Z1976,Z1976⟩,⟨(R Z2784 u120 120),(R (R Z6856 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4210 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1417,(R (R Z5307 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2229,(R (R Z6002 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3034,Z7093,Z3034,Z3034⟩⟩,⟨⟨Z926,Z4504,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5480,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6366,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3265 64),(R (R Z7313 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z7362,(R u65 Z19 65)⟩,⟨Z985,(R Z4543 u96 96),Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),Z6454,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3574,(R (R Z7667 u44 44) u108 108),(R u76 Z181 76)⟩,⟨Z1140,(R Z5065 u103 103),Z1140,Z1140⟩,⟨Z1863,(R (R Z5668 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2651 u20 20) u56 56),Z6704,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3793,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1327,Z5225,Z1327,Z1327⟩,⟨Z2041,Z5801,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6918,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4294 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5369 u20 20) u56 56) u96 96) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6088,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3059 64),Z7128,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R Z7494 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1029,Z4611,Z1029,Z1029⟩,⟨Z1750,(R (R Z5555 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3619,(R (R Z7712 u44 44) u108 108),(R u8 Z262 8)⟩,⟨Z1169,(R Z5104 u96 96),Z1169,Z1169⟩,⟨Z1936,(R (R Z5704 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2680 u120 120),Z6765,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),Z3874,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1357,(R (R Z5254 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R Z5835 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2985,(R (R Z7002 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z750,(R Z4379 u96 96),Z750,Z750⟩,⟨(R u93 Z1491 93),(R Z5415 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7153 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z7570,(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),Z4667,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1783,(R (R Z5583 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2551 113),Z6570,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3679,Z7771,(R Z299 u72 72)⟩,⟨Z1194,(R Z5143 u96 96),Z1194,Z1194⟩,⟨Z1963,(R (R Z5727 u96 96) u103 103),Z1963,Z1963⟩,⟨Z2759,Z6823,Z2759,Z2759⟩⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨Z2182,Z5868,Z2182,Z2182⟩,⟨Z3006,Z7057,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4471 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6252,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R (R Z7241 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7616 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1116,(R (R Z4710 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1824,(R Z5629 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6620,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3724,(R (R Z7820 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z5183 u56 56) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨Z1989,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1989,Z1989⟩,⟨Z2807,(R (R Z6863 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z593 76),Z4226,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1436 u12 12),(R Z5318 u20 20),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2233,Z6012,Z2233,Z2233⟩,⟨Z3041,Z7098,Z3041,Z3041⟩⟩,⟨⟨Z934,(R Z4516 u96 96),Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6404,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3271 64),Z7323,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7366,(R u65 Z23 65)⟩,⟨Z1017,(R Z4551 u96 96),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5535 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6462,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3585,(R (R Z7671 u44 44) u108 108),Z194⟩,⟨Z1145,(R Z5073 u20 20),Z1145,Z1145⟩,⟨(R Z1868 u108 108),Z5675,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2662,(R (R Z6724 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,⟨Z1332,Z5232,Z1332,Z1332⟩,⟨(R Z2051 u56 56),(R (R Z5811 u56 56) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2958,Z6956,Z2958,Z2958⟩⟩,⟨⟨Z696,(R Z4310 u20 20),Z696,Z696⟩,⟨(R u29 Z1474 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6108,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z7137,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z7508,(R u1 Z40 1)⟩,⟨Z1034,(R Z4626 u103 103),Z1034,Z1034⟩,⟨Z1755,(R Z5564 u103 103),Z1755,Z1755⟩,⟨Z2522,Z6534,Z2522,Z2522⟩⟩,⟨⟨Z281,Z3635,(R (R Z7716 u44 44) u108 108),Z281⟩,⟨Z1173,Z5122,Z1173,Z1173⟩,⟨Z1945,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2708 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3881,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1362,(R Z5259 u96 96),Z1362,Z1362⟩,⟨Z2133,(R (R Z5847 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2989,(R (R Z7017 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z776,(R (R Z4406 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1495 93),Z5426,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6154,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7175,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7579,Z88⟩,⟨(R u93 Z1082 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R (R Z5594 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z6575 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3684,(R (R Z7777 u44 44) u108 108),(R u8 Z304 8)⟩,⟨Z1198,(R Z5147 u96 96),Z1198,Z1198⟩,⟨Z1967,(R Z5733 u96 96),Z1967,Z1967⟩,⟨Z2770,Z6837,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4175 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1407,(R Z5289 u103 103),Z1407,Z1407⟩,⟨(R Z2186 u108 108),Z5883,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3024,(R (R Z7061 u44 44) u108 108),Z3024,Z3024⟩⟩,⟨⟨(R Z906 u20 20),(R Z4483 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1531 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6264,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3254,Z7269,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7639,(R u65 Z126 65)⟩,⟨Z1121,(R (R Z4715 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3738,(R (R Z7825 u44 44) u108 108),(R u8 Z356 8)⟩,⟨(R u93 Z1286 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,(R Z5766 u103 103),Z1998,Z1998⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6867 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4236,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1441,(R (R Z5341 u20 20) u96 96),Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z6034,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z7107,Z3045,Z3045⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4523 u96 96) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),Z7332,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,Z7341,(R u1 Z5 1)⟩,⟨Z969,(R Z4534 u96 96),Z969,Z969⟩,⟨(R u93 Z1593 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6432,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z139,Z3542,Z7652,Z139⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨Z1848,Z5651,Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3761,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1307,(R Z5196 u20 20),Z1307,Z1307⟩,⟨Z2003,(R (R Z5783 u56 56) u120 120),Z2003,Z2003⟩,⟨(R Z2839 u103 103),Z6889,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4254 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u76 Z1449 76),(R Z5358 u20 20),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3050,Z7112,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R (R Z7377 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1022,Z4588,Z1022,Z1022⟩,⟨Z1723,(R Z5540 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6484,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7701,(R u65 Z232 65)⟩,⟨Z1154,(R Z5091 u96 96),Z1154,Z1154⟩,⟨(R u45 Z1885 45),(R Z5684 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2670,Z6737,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z452 65),Z3850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R (R Z5243 u56 56) u120 120),Z1348,Z1348⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5823 u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2973,(R (R Z6975 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z714,Z4342,Z714,Z714⟩,⟨(R u93 Z1484 93),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6123,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z7142,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,Z7536,(R u1 Z45 1)⟩,⟨Z1039,(R Z4643 u103 103),Z1039,Z1039⟩,⟨Z1762,(R (R Z5573 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z6543 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3644,Z7745,Z292⟩,⟨Z1181,Z5133,Z1181,Z1181⟩,⟨Z1951,(R Z5719 u96 96),Z1951,Z1951⟩,⟨Z2731,Z6809,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z499 76),Z4122,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1380,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1380,Z1380⟩,⟨(R Z2159 u44 44),(R (R Z5857 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2994,Z7042,Z2994,Z2994⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4438 u103 103),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1500,(R (R Z5439 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6187,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3169 64),Z7218,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,Z7601,(R u1 Z99 1)⟩,⟨Z1096,(R (R Z4695 u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1814 u103 103),(R Z5606 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z310 8),Z3708,(R (R Z7798 u44 44) u108 108),(R u8 Z310 8)⟩,⟨(R u8 Z1204 8),Z5162,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1973,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨(R Z2781 u120 120),Z6848,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4190 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z5984,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3031,Z7086,Z3031,Z3031⟩⟩,⟨⟨Z922,(R (R Z4499 u56 56) u120 120),Z922,Z922⟩,⟨(R u93 Z1536 93),Z5476,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u128 128),Z7308,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7353,(R u1 Z11 1)⟩,⟨Z979,(R (R (R Z4539 u56 56) u96 96) u120 120),Z979,Z979⟩,⟨(R u64 Z1619 64),(R (R Z5528 u56 56) u120 120),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2490 49),Z6449,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3566,Z7663,(R (R Z165 u12 12) u20 20)⟩,⟨Z1137,Z5058,Z1137,Z1137⟩,⟨Z1856,(R Z5660 u96 96),Z1856,Z1856⟩,⟨Z2626,Z6676,Z2626,Z2626⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3767,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1321,Z5212,Z1321,Z1321⟩,⟨Z2035,Z5797,Z2035,Z2035⟩,⟨(R u113 Z2927 113),Z6905,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4270 u20 20) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1459 76),(R (R Z5364 u20 20) u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2303 45),(R (R Z6074 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3054,Z7120,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R Z7381 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1026,(R (R Z4606 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6501,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3616,Z7708,(R u8 Z249 8)⟩,⟨Z1161,Z5099,Z1161,Z1161⟩,⟨(R Z1920 u103 103),Z5699,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u120 120),Z6746,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨Z1354,(R Z5250 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2979,Z6990,Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4356 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6132,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u108 108),Z7148,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R Z7550 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4658 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1773,Z5580,Z1773,Z1773⟩,⟨(R u49 Z2532 49),Z6556,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3671,(R (R Z7751 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1187,(R (R Z5140 u96 96) u103 103),Z1187,Z1187⟩,⟨Z1960,(R Z5723 u96 96),Z1960,Z1960⟩,⟨(R Z2756 u56 56),Z6818,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z512,Z512⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨Z2172,(R (R Z5864 u56 56) u120 120),Z2172,Z2172⟩,⟨Z2998,Z7054,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4455 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5446 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6228,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R (R Z7231 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R (R Z7613 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1111,Z4704,Z1111,Z1111⟩,⟨Z1819,Z5622,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z6603 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3718,Z7809,(R Z347 u72 72)⟩,⟨Z1228,Z5173,Z1228,Z1228⟩,⟨Z1983,(R Z5746 u96 96),Z1983,Z1983⟩,⟨Z2785,Z6858,Z2785,Z2785⟩⟩,⟨⟨Z554,(R Z4211 u96 96),Z554,Z554⟩,⟨Z1420,(R (R Z5308 u56 56) u120 120),Z1420,Z1420⟩,⟨Z2230,(R (R Z6003 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3035,Z7095,Z3035,Z3035⟩⟩,⟨⟨Z927,Z4507,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z7316,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z7363 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z986,(R Z4546 u96 96),Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5532 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6456,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3575,(R (R Z7668 u44 44) u108 108),(R u76 Z182 76)⟩,⟨Z1142,(R (R Z5069 u56 56) u120 120),Z1142,Z1142⟩,⟨(R Z1865 u108 108),Z5670,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2652 u20 20),Z6713,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3794,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1328,Z5228,Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R (R Z5803 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2939 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5370 u20 20) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,Z7129,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,Z7501,(R u1 Z37 1)⟩,⟨Z1030,Z4615,Z1030,Z1030⟩,⟨Z1751,(R Z5561 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3620,(R (R Z7713 u44 44) u108 108),(R u8 Z263 8)⟩,⟨Z1170,Z5110,Z1170,Z1170⟩,⟨Z1937,Z5705,Z1937,Z1937⟩,⟨Z2681,Z6766,Z2681,Z2681⟩⟩,⟨⟨(R Z481 u12 12),Z3875,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R Z5837 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2986,(R (R Z7009 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z755 80),(R Z4380 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R Z5416 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7154 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R (R Z7571 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4670,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,(R Z5587 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3680,Z7772,Z300⟩,⟨Z1195,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1195,Z1195⟩,⟨Z1964,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z1964,Z1964⟩,⟨(R Z2760 u56 56),Z6831,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z530,(R Z4158 u103 103),Z530,Z530⟩,⟨Z1402,(R Z5285 u103 103),Z1402,Z1402⟩,⟨(R Z2183 u108 108),(R (R Z5869 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3009,Z7058,Z3009,Z3009⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5457 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6256,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3216 64),(R (R Z7250 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7634,(R u65 Z117 65)⟩,⟨Z1117,(R (R Z4711 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1825,(R (R Z5634 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6624,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3733,(R (R Z7821 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,Z5184,Z1254,Z1254⟩,⟨Z1993,(R Z5750 u96 96),Z1993,Z1993⟩,⟨(R Z2809 u56 56),(R (R Z6864 u44 44) u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4227,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨Z3042,Z7099,Z3042,Z3042⟩⟩,⟨⟨Z936,(R Z4518 u96 96),Z936,Z936⟩,⟨(R u29 Z1565 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),Z7324,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7368,(R u65 Z24 65)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5536 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3586,Z7689,(R u1 Z195 1)⟩,⟨Z1146,(R (R Z5077 u20 20) u96 96),Z1146,Z1146⟩,⟨(R Z1869 u108 108),(R (R Z5676 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2663,Z6731,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨Z2067,(R (R Z5812 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2959,Z6963,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z708 80),Z4322,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3070 64),(R (R Z7138 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7509,(R u1 Z41 1)⟩,⟨Z1035,(R Z4631 u103 103),Z1035,Z1035⟩,⟨Z1756,(R Z5565 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3637,(R (R Z7734 u44 44) u108 108),Z282⟩,⟨Z1175,(R (R Z5123 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1946,(R Z5715 u96 96),Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6774,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3884,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1368,(R (R Z5260 u96 96) u103 103),Z1368,Z1368⟩,⟨Z2136,(R (R Z5848 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2990,(R (R Z7019 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6156,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7176,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R (R Z7581 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R Z5599 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3688,(R (R Z7778 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1199,(R (R Z5153 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1968,(R (R (R Z5734 u56 56) u96 96) u120 120),Z1968,Z1968⟩,⟨Z2777,Z6840,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4176 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1408,(R Z5290 u103 103),Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z5907,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3026,Z7062,Z3026,Z3026⟩⟩,⟨⟨(R Z907 u20 20),Z4486,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1532 93),(R Z5461 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,(R (R Z6266 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3255,(R (R Z7272 u44 44) u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,Z7640,(R u65 Z127 65)⟩,⟨Z1122,(R (R Z4716 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1834,(R (R Z5647 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3741,(R (R Z7830 u44 44) u108 108),(R u8 Z357 8)⟩,⟨(R u93 Z1287 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R Z5767 u103 103),Z1999,Z1999⟩,⟨(R Z2835 u120 120),Z6869,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4238 u56 56) u120 120),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u76 Z1442 76),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2239 u108 108),Z6036,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3046,Z7108,Z3046,Z3046⟩⟩,⟨⟨(R Z959 u20 20),(R Z4526 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6418,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3283 64),Z7333,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7344,(R u1 Z8 1)⟩,⟨Z970,(R Z4536 u96 96),Z970,Z970⟩,⟨(R u93 Z1594 93),Z5522,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),Z6434,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z141,Z3543,(R (R Z7653 u44 44) u108 108),Z141⟩,⟨Z1134,Z4723,Z1134,Z1134⟩,⟨Z1850,(R (R Z5655 u96 96) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6656,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3762,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1309,(R (R Z5197 u20 20) u96 96),Z1309,Z1309⟩,⟨Z2030,(R (R Z5784 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6890,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4258 u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u76 Z1453 76),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2299 45),Z6064,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z7116,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R (R Z7378 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1023,(R Z4590 u103 103),Z1023,Z1023⟩,⟨Z1730,(R Z5541 u96 96),Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z6488,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,Z7702,(R u65 Z233 65)⟩,⟨Z1155,(R Z5094 u103 103),Z1155,Z1155⟩,⟨(R u109 Z1905 109),(R (R Z5689 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,Z6739,Z2674,Z2674⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1349,Z5244,Z1349,Z1349⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2975,Z6976,Z2975,Z2975⟩⟩,⟨⟨Z722,Z4351,Z722,Z722⟩,⟨(R u93 Z1485 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7143,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R (R Z7539 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1040,(R Z4646 u103 103),Z1040,Z1040⟩,⟨Z1763,(R (R Z5577 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z293,Z3647,(R (R Z7748 u44 44) u108 108),Z293⟩,⟨Z1182,(R (R Z5134 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1953,(R Z5720 u96 96),Z1953,Z1953⟩,⟨Z2734,Z6810,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z500 76),(R Z4126 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1381,(R Z5265 u96 96),Z1381,Z1381⟩,⟨Z2161,(R (R Z5858 u56 56) u120 120),Z2161,Z2161⟩,⟨Z2995,Z7044,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5440,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6194,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3183,(R (R Z7220 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R (R Z7605 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1101,(R (R Z4696 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1815,(R (R Z5613 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3710,(R (R Z7799 u44 44) u108 108),Z320⟩,⟨(R u8 Z1209 8),Z5164,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1974,(R Z5741 u96 96),Z1974,Z1974⟩,⟨(R Z2782 u120 120),(R (R Z6849 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4198,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1413,(R (R Z5299 u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z5992,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3032,(R (R Z7088 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z924,(R (R Z4500 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1552 u96 96),(R (R Z5477 u56 56) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2386 45),Z6354,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3262 u128 128),Z7311,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3324,(R (R Z7355 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z980,(R (R (R Z4540 u56 56) u96 96) u120 120),Z980,Z980⟩,⟨(R u64 Z1624 64),Z5529,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),Z6451,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3570,Z7664,(R u76 Z175 76)⟩,⟨Z1138,Z5059,Z1138,Z1138⟩,⟨Z1857,(R Z5661 u96 96),Z1857,Z1857⟩,⟨Z2628,Z6680,Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3773,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1322,(R (R Z5218 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u8 Z2037 8),(R (R Z5798 u56 56) u120 120),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2928 113),Z6906,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4282 u20 20) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u96 96),(R (R (R Z5365 u20 20) u96 96) u103 103),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3056,(R (R Z7121 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z7489,(R u65 Z34 65)⟩,⟨Z1027,(R (R Z4607 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6503,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3617,Z7709,(R u8 Z251 8)⟩,⟨Z1166,Z5100,Z1166,Z1166⟩,⟨Z1924,(R (R Z5702 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2678,Z6752,Z2678,Z2678⟩⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,⟨Z1355,Z5252,Z1355,Z1355⟩,⟨(R u45 Z2096 45),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2983,(R (R Z6994 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z747 u16 16),Z4363,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6134,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7150,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z7567,(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),(R (R Z4659 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1774,(R (R Z5581 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6560,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3672,(R (R Z7752 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1190,(R Z5141 u96 96),Z1190,Z1190⟩,⟨Z1961,(R Z5724 u96 96),Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z6821,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z524,(R Z4147 u96 96),Z524,Z524⟩,⟨Z1386,(R (R Z5273 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2179,(R (R Z5865 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6244,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3208 u128 128),Z7235,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R (R Z7614 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1113,Z4706,Z1113,Z1113⟩,⟨Z1821,(R Z5627 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3719,(R (R Z7818 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5174 u56 56) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z1984,(R (R (R Z5747 u56 56) u96 96) u120 120),Z1984,Z1984⟩,⟨(R Z2786 u120 120),Z6859,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z564,Z4219,Z564,Z564⟩,⟨Z1426,(R (R Z5309 u56 56) u120 120),Z1426,Z1426⟩,⟨Z2231,(R (R Z6004 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3037,Z7096,Z3037,Z3037⟩⟩,⟨⟨Z932,Z4510,Z932,Z932⟩,⟨(R u29 Z1556 29),(R Z5486 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),Z7320,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,Z7364,(R u65 Z21 65)⟩,⟨Z988,(R Z4547 u96 96),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),Z6458,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3581,(R (R Z7669 u44 44) u108 108),(R u76 Z187 76)⟩,⟨Z1143,Z5070,Z1143,Z1143⟩,⟨(R Z1866 u108 108),Z5671,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6719,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5230,Z1329,Z1329⟩,⟨(R u8 Z2045 8),(R (R Z5807 u56 56) u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2942,Z6929,Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4299 u20 20) u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5371 u20 20) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3063 64),(R (R Z7130 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3401,Z7503,(R u1 Z38 1)⟩,⟨Z1031,Z4618,Z1031,Z1031⟩,⟨Z1752,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2520 113),Z6520,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3632,(R (R Z7714 u44 44) u108 108),Z267⟩,⟨Z1171,(R (R Z5111 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1940,Z5706,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6770,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3879,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1359,Z5257,Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,Z7010,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z758 80),(R Z4391 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R Z5417 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7155 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z7573,(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,(R Z5590 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3682,Z7773,(R u8 Z302 8)⟩,⟨Z1196,(R Z5145 u96 96),Z1196,Z1196⟩,⟨Z1965,(R (R Z5729 u96 96) u103 103),Z1965,Z1965⟩,⟨Z2768,(R (R Z6832 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z531,(R Z4159 u103 103),Z531,Z531⟩,⟨Z1404,(R Z5287 u103 103),Z1404,Z1404⟩,⟨(R Z2184 u108 108),(R (R Z5870 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z7059,Z3018,Z3018⟩⟩,⟨⟨Z900,Z4478,Z900,Z900⟩,⟨(R u29 Z1509 29),(R Z5458 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6258,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3220 64),(R (R Z7258 u44 44) u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,Z7635,(R u65 Z118 65)⟩,⟨Z1118,(R (R Z4712 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1828,(R (R Z5639 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3735,(R (R Z7823 u44 44) u108 108),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5186,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,(R Z5752 u96 96),Z1994,Z1994⟩,⟨Z2828,(R (R Z6865 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4230,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z5336 u20 20) u56 56) u120 120),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2236 u108 108),Z6024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3043,(R (R Z7100 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z954,(R Z4519 u96 96),Z954,Z954⟩,⟨(R u29 Z1566 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3276 64),(R (R Z7325 u44 44) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R (R Z7370 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4573 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R (R Z7690 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1147,(R Z5079 u20 20),Z1147,Z1147⟩,⟨(R Z1870 u108 108),(R Z5680 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2664,Z6732,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z5234,Z1342,Z1342⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5813 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2962,(R (R Z6964 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z710 80),(R Z4326 u96 96),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1476 29),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,Z7139,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R (R Z7515 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1036,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1036,Z1036⟩,⟨Z1759,Z5567,Z1759,Z1759⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3639,Z7738,Z283⟩,⟨Z1178,Z5124,Z1178,Z1178⟩,⟨Z1947,(R Z5716 u96 96),Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3885,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1369,(R Z5261 u96 96),Z1369,Z1369⟩,⟨Z2156,(R (R Z5849 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2991,(R (R Z7020 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z807 80),Z4411,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),Z5430,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7181 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R (R Z7590 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z4687,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1811,(R Z5602 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3691,(R (R Z7779 u44 44) u108 108),(R u8 Z306 8)⟩,⟨Z1200,Z5155,Z1200,Z1200⟩,⟨Z1969,(R Z5736 u96 96),Z1969,Z1969⟩,⟨Z2778,(R (R Z6841 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z542 76),Z4179,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1409,(R Z5291 u103 103),Z1409,Z1409⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨Z3028,Z7064,Z3028,Z3028⟩⟩,⟨⟨Z908,Z4492,Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z5463 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R (R Z6268 u44 44) u108 108),Z2382,Z2382⟩,⟨(R Z3258 u128 128),(R (R Z7273 u44 44) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7641,(R u65 Z128 65)⟩,⟨Z1124,(R (R Z4718 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1837,(R (R Z5648 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3756,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1292 93),Z5191,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2000,(R (R Z5770 u56 56) u120 120),Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),Z6874,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4239 u56 56) u120 120),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1443,(R Z5349 u20 20),Z1443,Z1443⟩,⟨(R Z2240 u108 108),Z6040,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3047,Z7109,Z3047,Z3047⟩⟩,⟨⟨(R Z960 u20 20),(R Z4527 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7334,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z7345,(R u1 Z9 1)⟩,⟨Z971,(R (R (R Z4537 u56 56) u96 96) u120 120),Z971,Z971⟩,⟨(R u93 Z1595 93),Z5526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2476 80),Z6440,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u8 Z148 8),Z3547,(R (R Z7660 u44 44) u108 108),(R u8 Z148 8)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨Z1851,(R Z5658 u96 96),Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3763,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1310,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1310,Z1310⟩,⟨Z2032,(R (R Z5785 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2916,Z6893,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4262 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1454,(R Z5360 u20 20),Z1454,Z1454⟩,⟨(R u45 Z2300 45),Z6066,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z7118,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R (R Z7379 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1024,(R Z4591 u103 103),Z1024,Z1024⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3614,(R (R Z7705 u44 44) u108 108),Z244⟩,⟨Z1158,Z5097,Z1158,Z1158⟩,⟨(R u109 Z1906 109),(R (R Z5694 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u120 120),Z6740,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,⟨Z1352,Z5245,Z1352,Z1352⟩,⟨Z2083,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2083,Z2083⟩,⟨Z2976,Z6979,Z2976,Z2976⟩⟩,⟨⟨Z724,(R (R Z4354 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1486 93),(R Z5409 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6128,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u128 128),(R (R Z7145 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R (R Z7546 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1041,Z4655,Z1041,Z1041⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,(R (R Z7749 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1184,(R Z5138 u96 96),Z1184,Z1184⟩,⟨Z1954,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1954,Z1954⟩,⟨Z2754,(R (R Z6811 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z501 76),Z4130,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1382,(R Z5266 u96 96),Z1382,Z1382⟩,⟨Z2170,(R (R Z5859 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2996,Z7045,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5441,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3205 u128 128),Z7227,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,Z7608,(R u1 Z101 1)⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5620,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,Z3715,(R (R Z7800 u44 44) u108 108),Z340⟩,⟨(R u8 Z1215 8),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1975,(R (R (R Z5743 u56 56) u96 96) u120 120),Z1975,Z1975⟩,⟨(R Z2783 u120 120),Z6853,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4206,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1414,(R (R Z5303 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2215,Z5996,Z2215,Z2215⟩,⟨Z3033,Z7089,Z3033,Z3033⟩⟩,⟨⟨Z925,Z4503,Z925,Z925⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6362,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3263,Z7312,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7358,(R u1 Z18 1)⟩,⟨Z983,(R Z4542 u96 96),Z983,Z983⟩,⟨(R Z1627 u16 16),Z5530,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2494 49),Z6452,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3572,Z7665,(R u76 Z176 76)⟩,⟨Z1139,(R Z5062 u96 96),Z1139,Z1139⟩,⟨Z1860,(R Z5662 u96 96),Z1860,Z1860⟩,⟨(R (R Z2650 u20 20) u56 56),Z6696,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3774,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1323,(R Z5224 u96 96),Z1323,Z1323⟩,⟨(R u8 Z2039 8),Z5799,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2933 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R Z4286 u20 20),Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z5368 u20 20) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2307 45),Z6080,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3057 64),Z7126,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7492,Z35⟩,⟨Z1028,(R (R Z4608 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1749,Z5554,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3618,Z7710,(R u8 Z261 8)⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z1931,(R (R Z5703 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2679 u120 120),Z6756,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,⟨Z1356,Z5253,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2984,Z7001,Z2984,Z2984⟩⟩,⟨⟨(R Z748 u16 16),(R Z4378 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6136,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7152 u44 44) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7569,(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z4663,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1782,(R (R Z5582 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z298,Z3675,(R (R Z7769 u44 44) u108 108),Z298⟩,⟨Z1193,(R Z5142 u96 96),Z1193,Z1193⟩,⟨Z1962,(R (R Z5726 u96 96) u103 103),Z1962,Z1962⟩,⟨(R Z2758 u56 56),(R (R Z6822 u44 44) u108 108),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z525,(R Z4148 u96 96),Z525,Z525⟩,⟨Z1395,(R (R Z5281 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2180,Z5867,Z2180,Z2180⟩,⟨Z3005,Z7056,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4470 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5455 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6248,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z7240,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R (R Z7615 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨Z1822,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6614,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3721,(R (R Z7819 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R Z5179 u56 56) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨Z1987,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1987,Z1987⟩,⟨Z2787,Z6860,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4222 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5310,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨Z3038,Z7097,Z3038,Z3038⟩⟩,⟨⟨Z933,Z4512,Z933,Z933⟩,⟨(R u29 Z1557 29),(R Z5487 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z6386,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3270 64),Z7322,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,Z7365,(R u65 Z22 65)⟩,⟨Z1016,(R Z4550 u96 96),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5534 u96 96) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6460,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3582,(R (R Z7670 u44 44) u108 108),(R Z190 u72 72)⟩,⟨Z1144,Z5072,Z1144,Z1144⟩,⟨Z1867,(R Z5672 u103 103),Z1867,Z1867⟩,⟨(R (R Z2654 u20 20) u56 56),Z6723,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z3800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,(R (R Z5231 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u8 Z2048 8),Z5808,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2946,(R (R Z6952 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4300 u20 20) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5372 u20 20) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3065 64),Z7135,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R (R Z7505 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1033,(R Z4622 u103 103),Z1033,Z1033⟩,⟨Z1753,(R Z5563 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z3633,(R (R Z7715 u44 44) u108 108),Z272⟩,⟨Z1172,Z5118,Z1172,Z1172⟩,⟨Z1943,(R Z5712 u96 96),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6771,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3880,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1360,(R Z5258 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2988,(R (R Z7016 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z759 80),Z4394,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),(R Z5420 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7156 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z7576,Z87⟩,⟨(R u93 Z1077 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1791,Z5593,Z1791,Z1791⟩,⟨(R u113 Z2554 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3683,(R (R Z7776 u44 44) u108 108),(R u8 Z303 8)⟩,⟨Z1197,(R Z5146 u96 96),Z1197,Z1197⟩,⟨Z1966,(R (R Z5731 u96 96) u103 103),Z1966,Z1966⟩,⟨Z2769,Z6835,Z2769,Z2769⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4174 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1406,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R (R Z5871 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3023,Z7060,Z3023,Z3023⟩⟩,⟨⟨Z901,(R Z4482 u103 103),Z901,Z901⟩,⟨(R u29 Z1510 29),(R Z5459 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6260,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,(R (R Z7265 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R (R Z7636 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1119,(R (R Z4714 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1830,(R (R Z5643 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3737,(R (R Z7824 u44 44) u108 108),(R u8 Z354 8)⟩,⟨(R u93 Z1281 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1996,Z1996⟩,⟨Z2831,(R (R Z6866 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4235,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5340 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2237 u108 108),Z6030,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3044,Z7105,Z3044,Z3044⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4522 u96 96) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1567 29),Z5502,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6414,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3277 64),Z7326,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7371,(R u65 Z26 65)⟩,⟨Z1020,(R (R Z4575 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6472,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z7697,(R u65 Z226 65)⟩,⟨Z1148,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1871,(R Z5682 u103 103),Z1871,Z1871⟩,⟨Z2668,Z6735,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5816,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z711 80),(R Z4338 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,Z7140,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3424,(R (R Z7524 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1037,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1037,Z1037⟩,⟨Z1760,(R (R Z5568 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2525 49),(R (R Z6541 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3641,(R (R Z7741 u44 44) u108 108),Z290⟩,⟨Z1179,Z5129,Z1179,Z1179⟩,⟨Z1948,(R (R Z5717 u96 96) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6802,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3888,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1370,(R Z5262 u96 96),Z1370,Z1370⟩,⟨(R Z2157 u44 44),Z5851,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2992,Z7040,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4426 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5432 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6164,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7203,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7597,(R u1 Z91 1)⟩,⟨Z1091,(R (R Z4693 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1812 u103 103),(R Z5603 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3696,(R (R Z7780 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1201,(R Z5157 u103 103),Z1201,Z1201⟩,⟨Z1971,(R Z5737 u96 96),Z1971,Z1971⟩,⟨Z2779,Z6843,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z543 76),Z4183,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1410,(R (R Z5294 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2209,Z5968,Z2209,Z2209⟩,⟨Z3029,Z7066,Z3029,Z3029⟩⟩,⟨⟨Z920,Z4494,Z920,Z920⟩,⟨(R u93 Z1534 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3259 u128 128),(R (R Z7274 u44 44) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z7644,(R u65 Z129 65)⟩,⟨Z1125,(R (R Z4719 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1845,(R (R Z5649 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3758,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1293 93),Z5192,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,(R (R Z5775 u56 56) u120 120),Z2001,Z2001⟩,⟨(R (R Z2837 u103 103) u120 120),Z6875,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z618,(R (R Z4240 u56 56) u120 120),Z618,Z618⟩,⟨(R u76 Z1447 76),(R (R Z5352 u20 20) u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3048,Z7110,Z3048,Z3048⟩⟩,⟨⟨Z962,(R Z4530 u96 96),Z962,Z962⟩,⟨(R u93 Z1591 93),Z5511,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z6424 u44 44) u108 108),Z2435,Z2435⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7335,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35433 ok35433)
